# Publication notes

## Hexagon

Use only [hexagon/main.tex](hexagon/main.tex). It is a single pdfLaTeX manuscript, including its own bibliography and a link to the public certificate archive. It contains no external graphic, executable listing or required local input. See the [submission information](https://hexagonmath.org/about).

**Proposed title** — A recursive upper bound for the Ingleton violation with dependent inputs

**Contributor for confirmation** — Jacob A. Sussman. The submitting contributor supplies their own ORCID and chooses the distribution licence. No author approval, affiliation, licence grant or contact detail is asserted on their behalf.

**Subject** — Information theory (cs.IT), MSC 94A17.

**Abstract** — For four finite random variables, we bound the violation of Ingleton’s inequality by 0.146793059332051353 times the sum of the two conditional mutual informations between one input and the output pair given the other input. We give a rational coefficient and explicit integer certificates. Three lengths of a conditional resampling experiment contribute different inequalities. A scalar potential transfers the resulting estimate between experiments and retains a nonnegative remainder from the initial stage. The exact supremum normalized by joint entropy remains open.

**AI disclosure for review** — OpenAI ChatGPT contributed substantially to the mathematical construction, exploration of conditional-copy experiments, derivations, computer searches, certificate generation and testing, Lean development and writing. The human contributor directed the project. The scalar proof and several finite-law lemmas passed local Lean checks. Independent review and formal verification of the full entropy argument are outstanding.

The source compiled twice under pdfLaTeX. The local layout and coefficient checks passed. Verify the author and disclosure statements and review the analytic dependencies before release. This draft is a synthesis of earlier public work. No venue moderation outcome is implied.

## Palomar

The proposed standalone root is the contents of [lean/](lean/), with Comparator path `comparator.json`. The licence choice in the metadata is a **proposal only**. Do not apply a new root licence to the MathSlop monorepo for this purpose. Palomar inspects the entire submitted repository. Use a clean, dedicated repository for an approved release and include the final, matching licence at that root. See [Palomar's rules](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md).

The package includes the proposed Apache-2.0 text in a separate template, sourced from [SPDX](https://github.com/spdx/license-list-data/blob/main/text/Apache-2.0.txt). It is not operative here. After approval, an authorized maintainer may place it as LICENSE in the standalone root. Verify the authors and metadata, regenerate the manifest with the pinned release, run the clean Comparator check and update review status only to reflect completed checks. The submitted URL and revision must identify that immutable standalone snapshot. No tag, gist, author attestation or live registry request has been made.

The proposed Lean scope has an editorial risk. The three concrete projections may interest reviewers of entropy certificates. The recursion assumes the two-stage comparison and transfer. The kernel checks cover these implications. They leave open the construction and compatibility of the sampling experiments for the unrestricted information inequality. Assess significance at that narrower scope before registering. A goal for closing the gap is included separately.

## Prove2Me

See [the mission plan](prove2me/README.md), [proposal metadata](prove2me/proposal.json) and [goal source](prove2me/Goal.lean). The mission targets the full paper theorem. A live environment pin, field selection, independent statement audit, server compilation and human submission remain. These files are an offline draft. No account actions have occurred.
