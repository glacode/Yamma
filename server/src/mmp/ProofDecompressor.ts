//import { Assertion } from "../app";
import { Statement, ZIStatement, ZRStatement } from "../mm/Statements";
import { ProvableStatement } from "../mm/ProvableStatement";
import { LabeledStatement } from "../mm/LabeledStatement";
import { BlockStatement } from "../mm/BlockStatement";
import { Frame } from "../mm/Frame";
import { Verifier } from '../mm/Verifier';
import { Diagnostic } from 'vscode-languageserver';
import { MmParser, MmParserErrorCode } from '../mm/MmParser';
import { MmToken } from '../grammar/MmLexer';

export class ProofDecompressor {
    //#region DecompressProof

    //#region getCompressedInts
    // static getCompressedString(statementContent: string[]): string {
    //     const ep = statementContent.lastIndexOf(')');
    //     let compressedString = "";
    //     for (let index = ep + 1; index < statementContent.length; index++) {
    //         compressedString += statementContent[index];
    //     }
    //     return compressedString;
    // }

    failed: boolean;

    constructor(private diagnostics: Diagnostic[]) {
        this.failed = false;
    }

    //#region DecompressProof

    //#region getCompressedInts
    public static getCompressedIntsFromString(compressedString: string): number[] {
        const compressedInts: number[] = [];
        const charCodeA: number = 'A'.charCodeAt(0);
        const charCodeT: number = 'T'.charCodeAt(0);
        let numStart = 0;
        while (numStart < compressedString.length) {
            let numNext = numStart;
            while (compressedString[numNext] > 'T') {
                numNext++;
            }
            let val = 0;
            for (let i = numStart; i < numNext; i++) {
                const curChCode = compressedString.charCodeAt(i);
                val += 4 * Math.pow(5, (numNext - i)) * (curChCode - charCodeT);
            }
            val += compressedString.charCodeAt(numNext++) - charCodeA + 1;
            compressedInts.push(val);
            if (compressedString.length > numNext && compressedString[numNext] == 'Z') {
                numNext++;
                compressedInts.push(0);
            }
            numStart = numNext;
        }
        return compressedInts;
    }
    private getCompressedInts(provableStatement: ProvableStatement): number[] {
        // const compressedString = ProofDecompressor.getCompressedString(provableStatement.Content);
        const compressedString = provableStatement.compressedProofString;
        const compressedInts = ProofDecompressor.getCompressedIntsFromString(compressedString);
        return compressedInts;
    }
    //#endregion getCompressedInts

    //#region getDecompressedProof
    private addDiagnosticForNotALabelForAssertion(
        provableStatement: ProvableStatement,
        labelIndex: number
    ) {
        const labelToken: MmToken = provableStatement.compressedProofLabelsTokens[labelIndex];
        const message = `\
Theorem ${provableStatement.Label} : '${labelToken.value}' is not the label of an assertion or optional hypothesis`;
        MmParser.addDiagnosticError(message, labelToken.range,
            MmParserErrorCode.notALabelOfAssertionOrOptionalHyp, this.diagnostics,
            provableStatement.Label, labelToken.filePath);
        this.failed = true;
    }
    private addDiagnosticForLabelOfAProvableStatementWithFailedVerification(
        provableStatement: ProvableStatement,
        labelIndex: number
    ) {
        const labelToken: MmToken = provableStatement.compressedProofLabelsTokens[labelIndex];
        const message = `Theorem ${provableStatement.Label} : Provable statement ${labelToken.value} is in the ` +
            `theory, but its verification failed`;
        MmParser.addDiagnosticError(message, labelToken.range,
            MmParserErrorCode.labelOfAProvableStatementWithFailedVerification, this.diagnostics,
            provableStatement.Label, labelToken.filePath);
    }



    // adds the labels of the mandatory hyps ad the beginning of the proof labels
    getDecompressedProof(
        provableStatement: ProvableStatement,
        compressedInts: number[],
        labelToStatementMap: Map<string, LabeledStatement>
    ): Statement[] {
        const frame = <Frame>provableStatement.frame;
        const fHypCount = frame.fHyps.length;
        const eHypCount = frame.eHyps.length;
        const proofLabels = provableStatement.CompressedProofLabels;
        const labelCount = proofLabels.length;
        // const zCount = compressedInts.reduce(
        //     (previousValue, currentValue) => previousValue += (currentValue === 0 ? 1 : 0) )
        const zCount = compressedInts.filter(i => i === 0).length;
        const decompressedProof: Statement[] = [];
        let statement: Statement | undefined;
        let h = 0;
        while (!this.failed && h < compressedInts.length) {
            // compressedInts.forEach(j => {
            const j = compressedInts[h];
            let i = j;
            if (i === 0) {
                statement = new ZIStatement();
            } else {
                i -= 1;
                if (i < fHypCount) {
                    statement = frame.fHyps[i];
                } else {
                    if (i < fHypCount + eHypCount) {
                        statement = frame.eHyps[i - fHypCount];
                    } else {
                        i -= (fHypCount + eHypCount);
                        if (i < labelCount) {
                            //  statement = (<BlockStatement>provableStatement.ParentBlock).LookUpStatement()
                            const currentLabel = proofLabels[i];
                            // statement = <Statement>labelToStatementMap.get(currentLabel);
                            statement = Verifier.getProofStatement(currentLabel,
                                labelToStatementMap, <BlockStatement>provableStatement.ParentBlock);
                            if (statement == undefined)
                                this.addDiagnosticForNotALabelForAssertion(provableStatement, i);
                            else if (statement instanceof ProvableStatement && statement.isProofVerificationFailed)
                                this.addDiagnosticForLabelOfAProvableStatementWithFailedVerification(
                                    provableStatement, i);
                        } else {
                            i -= labelCount;
                            if (i < zCount) {
                                statement = new ZRStatement(i);
                            } else {
                                //TODO mar 12 consider adding Diagnostic. For example, see metamath error message
                                // for nnawordex if at the beginning of the proof you replace BEFZCEF with BEFCCEF
                                this.failed = true;
                                // throw new Error("Couldn't uncompress proof.");
                            }
                        }

                    }

                }
            }
            if (statement instanceof Statement)
                decompressedProof.push(statement);
            h++;
        }
        return decompressedProof;
    }
    //#endregion getDecompressedProof

    /** it tries to decompress the proof of a ProvableStatement; it will set the value of the failed property;
     * it will return diagnostics if error are encountered
    */
    DecompressProof(provableStatement: ProvableStatement,
        labelToStatementMap: Map<string, LabeledStatement>): Statement[] {
        this.failed = false;
        const compressedInts: number[] =
            this.getCompressedInts(provableStatement);
        const decompressedProof: Statement[] =
            this.getDecompressedProof(provableStatement, compressedInts, labelToStatementMap);
        return decompressedProof;
    }
    //#endregion DecompressProof
}

