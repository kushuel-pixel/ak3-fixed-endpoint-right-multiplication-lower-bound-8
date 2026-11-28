# AK(3) fixed-endpoint right-multiplication lower bound

**Theorem.** Every finite path of the 14 allowed moves from the fixed ordered pair `S = (f, r)` to `(a, b)` has at least eight right multiplications. A right multiplication replaces either row by its product on the right with the other row or its inverse. Inversions and conjugations may occur anywhere, with no bound on intermediate word length or on the total number of moves. [Exact endpoint words](endpoint-source/proof/AK3SSevenWords.lean)

This is Hiromu Yasuno's follow-up to **ACC-P000039**, using the same fixed endpoints as **ACC-P000034**. ACC-P000039 reduced every path of cost below eight to the right-multiplication orders **ABABAB** and **BABABA**. The proof here excludes both. ACC-P000039 also verifies the equivalence of the reduced-word and free-group endpoint formulations. Reachability and attainment at eight remain open in this argument. The connecting paths involving `E₃` in ACC-P000034 can change the right-multiplication count.

## Proof and evidence

- The ACC follow-up text includes the title, claim fields, references, and pinned supporting-materials commit. [ACC submission text](submission/acc_followup_en.txt)
- Read the [English paper](submission/AK3_lower_bound_en.pdf) or the [editable source](submission/manuscript_en.md).
- The Lean reduction gives a product of three conjugates as a necessary condition for alternating six. The assembly lemma combines its obstruction with the earlier endpoint alternative. [Reduction](verified/AK3AlternatingSharedTriple.lean) · [Assembly lemma](submission/AK3SubmissionReduction.lean) · [Lean audit](submission/AK3SubmissionReduction.log)
- The surface argument and integer certificates reduce the conjugate-product problem to five cases. The phase-labelled Python and C++ search excludes them all. [Five cases and proof notes](verified/AK3C0FinalExclusion_ja.md) · [Search results](verified/AK3C0FinalBands.log)

## Replay the integer certificates and search

Run from the repository root with Python 3.10 or later and a C++20-capable G++ compiler. The launcher checks the area and sign bounds, verifies coverage of the five final cases, and runs their searches. It uses one job by default. Allow several minutes for the searches.

~~~sh
python3 -E -B verify.py --jobs 4
~~~

The last line is `Verified the integer bounds and all five final forward cases.` The saved run records the result and node count for each case. [Replay launcher](verify.py) · [Replay log](submission/AK3SubmissionReplay.log)

## Replay the Lean reductions

The pinned ACC-P000039 archive records the completed clean build of its 925 project modules and a separate check of the free-group endpoint equivalence. For this follow-up, Lean rebuilt the three-conjugate reduction and the assembly lemma against the prior compiled dependencies. The assembly lemma takes the homomorphism and the obstruction as hypotheses. The manuscript constructs the homomorphism, checks the input identities with the generator, and proves the surface reduction by hand. The Python and C++ replay checks the integer bounds and searches that give the obstruction. [Prior clean-build log](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication/blob/f778250bd0d4f8dd33f338599d0e1089e3e55b97/evidence/research-clean.log) · [Endpoint equivalence audit](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication/blob/f778250bd0d4f8dd33f338599d0e1089e3e55b97/evidence/submission-import.log)

The accompanying notes provide the Lean 4.35.0 build commands and PDF generation commands. [再検算手順](submission/README_ja.md) · [日本語原稿](submission/AK3_lower_bound_ja.pdf)
