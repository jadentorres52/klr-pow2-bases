# Authors' checklist for `cie2027.tex`

This checklist covers what the authors should check before submitting to CiE 2027 (LNCS) and before posting to arXiv.

1. Placeholders
2. Decisions for the authors (judgment calls already made in the draft)
3. Citations: what was checked, and how
4. Claims to check
5. What could not be verified
6. Commands

## Build status

`pdflatex`, `bibtex`, `pdflatex`, `pdflatex` with `llncs.cls` v2.24 (TeX Live 2023, package `texlive-publishers`) gives:

- no errors;
- no undefined references or citations;
- no overfull or underfull boxes.

The only warning is the harmless `amsmath`/`llncs` message about redefining `\vec`.

**Page counts** (26 pages in total):

- **Main text:** pages 1–13, references included. The references start on page 12 and end on page 13. The CiE limit is 15 pages.
- **Appendix:** pages 14–26 (Appendices A–F, 13 pages). It starts on a new page after the references.

**Files:**

- `paper/cie2027.tex`: one self-contained source.
- `paper/cie2027.bib`.
- `paper/cie2027.bbl`: kept so arXiv does not need BibTeX.
- `paper/cie2027.pdf`.
- `paper/WALKTHROUGH.md`.
- this checklist.

**`[CITATION NEEDED]`:** none appears in the paper. Every cited statement was found in its source or in a bibliographic record. Section 5 lists the places where the source could be read only in part, or only through a fetch tool that returns extracts rather than the full text.

---

## 1. Placeholders

| Where | Placeholder or item | Notes |
|---|---|---|
| Title page and running head | `[Your name]` | Add `\orcidID{…}` if wanted. The author order follows the brief: [Your name], then Kjos-Hanssen. |
| Title page | `[Your affiliation]` | |
| §1, paragraph *Use of generative AI* | `[AI system and model]` | The authors settle the final wording (see 2.10). |
| End of main text, `credits` block | "Disclosure of Interests" | The draft says there are no competing interests. Confirm or change. LNCS camera-ready versions need this block. |
| Kjos-Hanssen's details | ORCID, e-mail, address | See the note below. **He should confirm all three.** |

**Kjos-Hanssen's ORCID, e-mail and address.**

- **ORCID: 0000-0002-6199-1755.** This is the iD linked from his arXiv author page, and csauthors.net gives the same one.
- **E-mail: `bjoernkh@hawaii.edu`.** Taken from his department page.
- **Address:** "Department of Mathematics, University of Hawai‘i at Mānoa, Honolulu, HI 96822, USA".
- **Discrepancy with an earlier paper.** His 2022 LNCS-style preprint arXiv:2204.13297 prints the ORCID 0000-0002-1825-0097 and the e-mail `bjoern.kjos-hanssen@hawaii.edu`. That ORCID is ORCID's well-known demonstration record for the fictitious "Josiah Carberry", so it was not used here.

---

## 2. Decisions for the authors (judgment calls made in the draft)

1. **Title:** "Kolmogorov–Loveland Randomness in Multiplicatively Dependent Bases".

2. **What Theorem 1 states.**
   - Theorem 1 is about sequences X ∈ [r]^ω and their views V_a X, exactly as `GeneralStatement` is.
   - Remark 2 translates it into statements about reals, which is how Question 11.9 is phrased. The translation uses that r-adic rationals have computable expansions, which are not KL random.
   - Remark 2 also contains the elementary reduction "multiplicatively dependent ⇒ b = r^a, b′ = r^c".
   - **Neither part of Remark 2 is formalized**, and the remark says so. Keep it, cut it, or ask for a formal proof.

3. **"Answers Question 11.9 for multiplicatively dependent bases."** For such bases, "b′ is a power of b" holds exactly when a ∣ c, so the answer is *yes* for every dependent pair. The paper claims nothing about independent pairs.

4. **Numbering.** The `llncs` option `envcountsame` puts all results on one counter: Theorem 1, Remark 2, Theorems 3–6, Definitions 7–10, …, Lemma 31. All cross-references use `\ref`, so removing the option is safe.

5. **Notation:** KL_q, PKL_q and ML_q; V_a for views; sel_{M,ρ} for selections; E_c and O_c for the even and odd c-blocks; BR_a for "no a-block-respecting strategy succeeds".

6. **Attribution of the binary partial = total theorem to Merkle.** Sources checked:

   | Source | What it attributes to Merkle | Cites |
   |---|---|---|
   | MMNRS (remark after Definition 4, and the Introduction) | the binary theorem | Merkle, JSL 68 (2003) |
   | Bienvenu's thesis, Remark 1.7.7, p. 35 | the parity argument | his [45] = JSL 2003 |
   | Kjos-Hanssen, Remark 2.3 | partial = total in base 2 | his [9] = JSL 2003 and [10] = MMNRS |
   | Rute (arXiv:1203.5535v4, §9.1) | "partial KL randomness is the same as KL randomness" | his [29] (entry not seen) |
   | Miller–Nies (§6, after Definition 6.1) | the binary theorem | Merkle, CCC 2003 |

   The paper cites MMNRS, JSL 2003, Bienvenu, Miller–Nies, CCC 2003 and Rute §9.1, each for what it says. The two Merkle papers are paywalled, so it was not checked which one contains the proof. The evidence points to JSL 2003, which is cited by three of the five sources, including MMNRS, of which Merkle is a coauthor. Decide whether to keep the CCC citation.

7. **Novelty claims.** The draft makes three:
   - "Two things are new here" (§3, about Theorem 14): an arbitrary alphabet, and real-valued capital that is only approximable.
   - "Two ingredients of the proof hold for every finite alphabet": Theorems 5 and 6.
   - Items (1)–(6) of §6 present the r-ary changes as ours.

   Searches on 7 and 10 December 2026 found no treatment of any of the following:
   - partial versus total strategies over more than two letters;
   - the splitting theorem over more than two letters;
   - an r-ary Liu–Meng construction.

   The paper avoids the word "first". Consider asking experts before submission, for example Merkle, Bienvenu, Miller or Nies.

8. **The r-ary stage construction** (Appendix E, paragraph "The stage construction").
   - It is a structured outline of Liu–Meng §§4–6 with the r-ary changes, not a self-contained proof.
   - Every ingredient that changes over r letters has a full proof: Lemmas 27–31.
   - The unchanged ingredients are cited to Liu–Meng: pools (Lemma 3), sparse candidates (Lemma 4), the estimates (6)–(11) and the descriptions. All of them are formalized for [r].
   - The paragraph is deliberately not a numbered result. In Lean it is the combination of `ConfinedStageConstruction.exists_sequence`, `StageEstimates.ae_summable_forcedWager`, `BlockRandomness.ae_not_succeeds` and `BlockProduct.ae_all_blocks`.
   - Decide whether this level of detail is enough for the programme committee.

9. **The remark at the end of §3 on MMNRS strategies.**
   - **The formalized direction.** The audit proves in Lean that every MMNRS strategy with rational stakes yields one of our partial strategies with at least the same successes. So PKL_2 implies MMNRS-KL randomness.
   - **The informal converse.** The draft adds a converse: Liu–Meng's Lemma 2 gives positive rational capital with the same scan rule, and its stakes form an MMNRS stake function.
   - **This converse is not formalized**, and the text says so. Keep it, drop it, or formalize it.

10. **The AI-use paragraph.**
    - **Model.** It is written in our own words and modelled on Liu–Meng's "Use of generative AI" section, which states the model, the use for the construction and the proof, the use for drafting, and the authors' responsibility.
    - **What it says.** It follows the brief: the AI found the proofs, wrote the formalization and drafted the manuscript; the formalization was independently checked; the authors take full responsibility.
    - **Two additions to confirm.**
      - A sentence that the klr library was itself developed with AI agents, "as recorded in its repository". Kjos-Hanssen's acknowledgements say his proofs were sketched by Claude Fable 5.2 and ChatGPT 6 Pro and formalized in Lean by ChatGPT.
      - The description of the audit as having "replayed the proofs with `leanchecker` and with the independent kernel nanoda". This comes from the brief alone; see 5.1.

11. **Repository reference.**
    - The paper cites commit `ce52fcf54ccd…` of `main`, which contains every Lean file the paper uses. Both CI checks passed on it ("lean" and "comparator", checked through the GitHub API).
    - The tag `v1-audited` exists only in a local clone, because the git proxy refused the tag push. No tag was created here.
    - If you create a release tag at `ce52fcf`, for example `cie2027`, replace the commit by the tag in §8 and in the `repo` entry of the `.bib` file.

12. **Placement of tables.** Table 1 (main results → Lean names) is in §8. Table 2 (appendix results and audit → Lean names) is in Appendix F and floats to the last page.

13. **Fonts and layout.**
    - `lmodern` is loaded so that T1 fonts are scalable, which `microtype` needs.
    - `\emergencystretch=2em` and a slightly stretchable `\Urlmuskip` let long Lean names break.
    - Lean names are set with `\lean{…}`, a `url` command that breaks at `.`, `_`, `/` and `-`.

14. **Open questions (§9).** Three are listed:
    - multiplicatively independent bases;
    - general splits over q > 2 letters. The draft says we expect the method to extend but have only checked the even/odd case.
    - the arithmetical complexity of separating sequences, which refers to Kjos-Hanssen's Theorem 1.4 (a binary separating sequence computable in ∅⁽⁵⁾).

    Edit as desired.

15. **Liu–Meng's L² argument.** The paper uses the factorization of Lemma 28, as the formalization does, and says so in §8 ("Departures from the written proofs").

16. **Proof of Lemma 29 (success).** The paper proves the damping step with log(1+x) ≤ x − x²/4. klr's formal proof (`Klr.normalization_preserves_unbounded_capital`) uses a coefficient 1/6 instead. A LaTeX comment records the difference.

17. **Theorem 6 (KL ≠ ML over [r]).** The paper derives it from Lemma 31 with M = 1. Lean uses the unconfined `StageConstruction`/`StageRecursion` with the description test for the whole sequence. A LaTeX comment records this.

18. **Wording about Kjos-Hanssen's Remark 11.7.** He describes how the method "should" give bases 2^k versus 2, and notes that this case is not formalized. The paper says he "indicates how the same method should separate" them; it does not say he proved it.

19. **Nies.** Following Kjos-Hanssen's §1, the paper attributes the base-invariance question for KL randomness to Nies, as recorded open in Rute §9. Check whether to cite an original source for Nies's question.

20. **Rute's section numbers** are those of arXiv:1203.5535v4, which the `.bib` entry now says. The journal version (MLQ 62, 2016) was not seen.

---

## 3. Citations: what was checked, and how

Kjos-Hanssen's and Liu–Meng's papers, Rute's preprint and Bienvenu's thesis were read on 10 December 2026 through a web-fetch tool. That tool returns extracts and answers to questions about a page, not the page itself. The authors should still read the cited passages themselves.

| Key | Checked against | Supports | Still to check |
|---|---|---|---|
| `LiuMeng2026` | arXiv abstract page (v1, 23 Nov 2026); arXiv PDF | Title and authors. Total scan rules with uniformly computable capital (§2). Lemma 2: same scan rule, positive rational capital, Σh² ≤ ½. Lemma 3: pools, with τ ∈ (0,1); the formal version has τ < ¼, and the paper says "in the form formalized in klr". Lemma 4: M = r⁸, m = r², J = M³. §3 affine constraints and the test; §4 preparation (Lemmas 2–4); §5 stage construction, (6)–(9), horizon, syndrome and description bound; §6 measure and capital bound, (10)–(11). The capital bound uses an L² martingale. "Use of generative AI" section. | — |
| `KjosHanssen2026` | arXiv abstract page (v1, 28 Nov 2026); arXiv HTML | Theorem 1.1 (base 4, not base 2). Proposition 1.2 (b ⇒ b^k). Theorem 1.4 (a separating sequence ≤_T ∅⁽⁵⁾). §1: ML, computable and Schnorr randomness are base invariant; computable randomness by Brattka–Miller–Nies; KL base invariance a question of Nies, recorded open in Rute §9. §2: base-b strategies as in our Definition 8. Remark 2.3: partial = total in base 2, citing Merkle JSL and MMNRS; partial strategies in base 4 not treated. Theorem 3.1 = MMNRS Theorem 12. Remarks 11.7, 11.8 (bits b1,b2 and b2,b3 of each group of six; needs Theorem 3.1 over a four- or eight-letter alphabet) and 11.10. Question 11.9. Bibliography entry for klr. | All of these are paraphrased; re-read §11 against our wording. |
| `klr` | GitHub clone, HEAD `4fbf830` of 2026-11-28; title as in Kjos-Hanssen's bibliography [6] | Formalizes Liu–Meng; binary rational-wager totalization (`docs/miller-nies.md`); confined stage construction; base four; AI development | — |
| `MMNRS2006` | Bibliographies of Kjos-Hanssen ([10]) and Bienvenu ([47]): APAL 138(1–3), 183–210; contents checked in a 2005 preprint version and in the STACS 2005 version | Remark after Definition 4; Theorem 12 (splitting, also cited as Theorem 12 by Kjos-Hanssen); §2 definitions (scan rule, stakes in [0,2]) | Theorem and definition numbers in the journal version |
| `Merkle2003jsl` | Project Euclid / Cambridge records: JSL 68(4) 1362–1376, DOI 10.2178/jsl/1067620192; the same data in Bienvenu [45] and Kjos-Hanssen [9] | Cited as MMNRS's, Bienvenu's and Kjos-Hanssen's source | Contents (paywalled); see 2.6 |
| `Merkle2003ccc` | Bienvenu [44]: "IEEE Conference on Computational Complexity (Complexity 2003), pages 230–235, IEEE Computer Society, 2003" | Miller–Nies's source | Contents. The journal version (JCSS 74(3), 2008, 350–357) has an abstract that does not mention KL randomness. |
| `MillerNies2006` | BSL 12(3) 390–410; Kjos-Hanssen [11]; text of §6 in a preprint copy | After Definition 6.1: two total (even primitive recursive) strategies, citing Merkle CCC 2003 | Section and definition numbers in the journal version |
| `Bienvenu2008` | Thesis PDF (labri.fr): Université de Provence, defended 4 April 2008 | Remark 1.7.7, p. 35: parity argument, attributed to Merkle, pointing to [45] | — |
| `Rute2016` | arXiv:1203.5535v4 (22 Apr 2015); journal record MLQ 62(4–5) 335–366, DOI 10.1002/malq.201200089 | §9: KL base invariance not known. §9.1: "Merkle [29] showed that partial KL randomness is the same as KL randomness". | Section numbers in the journal version |
| `MSU1998` | Reference lists of Liu–Meng and others: TCS 207(2) 263–317 | Notion of KL randomness; ML ⇒ KL | — |
| `MartinLof1966` | Liu–Meng [1]: Inform. Control 9, 602–619 | ML randomness | — |
| `DowneyHirschfeldt2010` | Springer and dblp records | Background | — |
| `Lean4` | Springer chapter record, DOI 10.1007/978-3-030-79876-5_37 | — | — |
| `Mathlib` | arXiv 1910.09336; ACM DOI 10.1145/3372885.3373824 | — | — |
| `nanoda` | GitHub README of `ammkrn/nanoda_lib`: "an external type checker for the Lean 4 programming language and theorem prover"; by Chris Bailey (`ammkrn`) | Independent kernel | — |
| `repo` | This repository; GitHub API: check runs "lean" and "comparator" on `ce52fcf` both succeeded | §8 | Possibly replace the commit by a tag (2.11) |

**Searches for related work,** as the brief required, run on 7 and 10 December 2026:

- **Base invariance of KL randomness after 28 November 2026.** Nothing besides Kjos-Hanssen's paper.
- **Partial versus total strategies over finite alphabets.** Nothing beyond the binary results above. Other papers state the binary result with a citation; these were not cited and their cited entries were not checked:
  - Bienvenu–Hölzl–Kräling–Merkle, arXiv:0907.2324;
  - "Kolmogorov-Loveland betting strategies lose the Betting game on open sets", arXiv:2403.19817.

---

## 4. Claims to check

### 4.1 Every result matches its Lean statement

All 62 Lean names in Tables 1–2 and the two names in the §8 text (`KLGen.general_klRandom_iff`, `KLGen.general_mlRandom_iff`) were checked to be declared in the sources with exactly these names. The check parsed the namespaces of `KLBase`, `KLGen` and `audit`. Each statement was compared by hand with the Lean source.

The hypotheses are the Lean ones. The paper's "r ≥ 1" stands for `NeZero r`, and "a ≥ 1" for `0 < a`.

| Paper | Lean | Notes |
|---|---|---|
| Thm 1 | `KLBase.General.generalStatement` | exactly `GeneralStatement` |
| Thm 3 | `KLBase.partialTotalStatement` | q ≥ 2 as in the frozen statement; `partialKLRandom_iff_klRandom` also covers q ∈ {0,1} |
| Thm 4 | `KLBase.combinedStatement` | exactly `CombinedStatement` |
| Thm 5 | `KLGen.klRandom_even_or_odd` | r ≥ 1, c ≥ 1 |
| Thm 6 | `KLGen.exists_klRandom_not_mlRandom` | |
| Prop 11 | five declarations (Table 1) | |
| Prop 12 | `KLGen.mlRandom_baseView_iff` | |
| Lemma 13 | `KLGen.Selection.not_mlRandom_of_comp` | |
| Thm 14 | `KLBase.Totalize.exists_strategy_succeeds` | Lean proves the scheduler's scan rule and capital primitive recursive (`primrec_query`, `primrec_rationalCapital`) |
| Thm 16 | `KLGen.klRandom_baseView_iff` | |
| Prop 17 | `KLGen.BlockRespecting.of_dvd`, `KLGen.klRandom_baseView_of_dvd` | |
| Thm 18 | `KLGen.BlockSplitting.blockRespectingRandom_even_or_odd` | |
| Thm 19 | `KLGen.ResidueConstruction.exists_blockRespectingRandom_residues_not_mlRandom` | the prime is `Nat.minFac r` |
| Lemma 20 | `KLBase.sharesBlock_of_not_dvd` | |
| Thm 21 | `KLGen.exists_separation_of_not_dvd` | |
| Cor 22 | `KLBase.General.milestoneStatement` | |
| Lemma 23 | `KLBase.PartialScanRule.measure_exceeds_pow_le` | |
| Lemmas 24, 25 | `KLBase.Totalize.ratio_le_gain`, `KLBase.Totalize.reaches` | |
| Lemma 26 | `KLGen.BlockScheduler.not_blockRespectingRandom_of_bets` | |
| Lemma 27 | `KLGen.AffineAnswer.mass_next_digit_{class, of_no_rank_drop, of_rank_drop, of_free}` | only (b) assumes disjoint supports, as in Lean |
| Lemma 28 | `KLGen.FairForced.ae_bounded_capital` | |
| Lemma 29 | `KLBase.Strategy.normalize` and eight related declarations | |
| Lemma 30 | `KLGen.ResiduePools.exists_fixed_partitions_shifted_pools` (+ `KLGen.BlockRespecting.reads_iff`) | τ ∈ (0, ¼) as in Lean |
| Lemma 31 | `KLGen.ResidueDescription.not_mlRandom_sel_of_blocks` | |

Three things in the paper are not single Lean declarations:

- Remark 2;
- the MMNRS converse at the end of §3;
- the stage construction paragraph.

The paper says so for each.

### 4.2 Claims about the formalization (checked on `ce52fcf`)

- **Size.**
  - `KLBase`: 26 files, 6530 lines.
  - `KLGen`: 116 files, 23320 lines, of which `KLGen/LM` has 99 files and 18781 lines.
  - `audit`: 2 files, 767 lines.
- **Versions.** Lean 4.36.0 and Mathlib v4.36.0 (`fc4f59e5`), from `lean-toolchain` and `lake-manifest.json`.
- **Libraries.** `lake build` builds the default targets `Klr`, `KLBase` and `KLGen` (`lakefile.toml`).
- **Statement files** (the paper describes them this way in §8).
  - `StatementGeneral` imports only Mathlib.
  - `StatementPartial` imports Mathlib and `KLBase.Statement`, which imports only Mathlib.
  - `StatementCombined` imports `StatementPartial` and `StatementGeneral`.
- **Forbidden constructs.** None of `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe` or `axiom` occurs in `Klr`, `KLBase`, `KLGen` or `audit`. The word "admit" appears only in English comments.
  - `Challenge.lean` contains two deliberate `sorry`s (Palomar statement templates). The proved libraries do not import it.
- **CI on `ce52fcf`**, from the "lean" job log:
  - "Build completed successfully (8234 jobs)", with no "declaration uses 'sorry'" warning.
  - The CI axiom audit: "audited 5669 declaration(s) under 'Klr'; all within the allowlist [propext, Classical.choice, Quot.sound]". It covers the `Klr` namespace only.
  - CI does **not** run `leanchecker` or nanoda: both are switched off in the `lean-action` configuration and the steps are skipped.
  - The separate "comparator" job replays, with nanoda and con-ron, only klr's binary statements `PalomarKlr.separation` and `PalomarKlr.strict_inclusion`, not the theorems of this paper.
- **`#print axioms`.** The agents' reports give `[propext, Classical.choice, Quot.sound]` for the main theorems and their components (`scripts/AxiomCheck*.lean`). §8 infers from the absence of forbidden constructs that no other axiom can occur in any declaration of the tables. That is an inference, not a run on every entry; §6 shows how to run them all.
- **The audit's own claims.** The two audit files prove:
  - undefined partial strategies never succeed (`not_succeeds_of_*`);
  - computable sequences and their views are not KL random;
  - freshness on unreachable histories restricts nothing (`repairScan_transcript`);
  - the MMNRS embedding.

  `audit/MMNRSEmbedding.lean` says it audits commit `590f256` (branch `combined`).

### 4.3 Claims about other papers (paraphrased; re-read the sources)

- **§1, Kjos-Hanssen:**
  - Theorem 1.1, Proposition 1.2, Remarks 2.3, 11.7, 11.8 and 11.10, Question 11.9 and Theorem 1.4;
  - his §1 on base invariance and on Nies's question;
  - his method: parity constraints alternately in the even and odd halves.
- **§6, Liu–Meng:**
  - fair and forced bits;
  - normalization;
  - pools that are read with high probability or missed in large numbers;
  - sparse candidates;
  - estimates (6)–(11);
  - descriptions of length about half the rank;
  - one fixed program per stage with the rank, a candidate index and bounded advice.
- **§3, MMNRS:** partial scan rule; stake function with values in [0,2]; the run is undefined when the scan or the stake is undefined.

### 4.4 Mathematical points worth a second reading

The paper's proofs were rechecked line by line in this session. These are the delicate spots:

- **Lemma 24:** ℓ_e ≥ w(σe) − 2δ, and the use of w ≥ ½.
- **Lemma 25:** (½ + 2x)(1 − x) ≥ ½ + x for x ≤ ¼.
- **Theorem 18:** the cutoff κ(n) = r(n+1)+n+6, the tail bound r^{n+1}·2^{−κ(n)−1} ≤ 2^{−n−6}, and the reserve 15/32.
- **Lemma 26:** the case C = 0 (now defined as the zero wager), and the progress argument.
- **Lemma 29:**
  - log(1+x) ≤ x − x²/4 on (−1,1);
  - log(1+h) ≥ h − h² on [−½,½];
  - the Abel summation;
  - the two cases. The proof uses δ ≤ 1, which holds because C₀ = 1.
- **Lemma 30:** weights ½ and ¼, so Φ ≥ ¾ on the class and Φ ≤ ¼ off it.

---

## 5. What could not be verified

1. **The audit reports.** The brief says that "the final reports of all agents and both audit reports are pasted at the end". Only the two agent reports (partial strategies; general bases) were included, both times the brief was sent. Everything the paper says about the audit comes from the brief and from the audit's own files:
   - that it was independent;
   - that it reviewed the definitions and statements;
   - that it replayed the proofs with `leanchecker` and nanoda.

   CI does not run these two checkers for this paper's theorems (4.2). Please confirm:
   - the scope of the `leanchecker` and nanoda runs: which declarations, and at which commit (the audit file names `590f256`);
   - whether the auditor was a person or another AI system.
2. **A local Lean build.** This machine has 2 cores and 7 GB of memory, and the Mathlib cache host is refused by the proxy. The build was therefore not repeated here. The paper relies on the CI run for `ce52fcf` and on the agents' reports.
3. **Full texts.** Kjos-Hanssen's and Liu–Meng's papers, Rute's preprint and Bienvenu's thesis were consulted through a fetch tool that returns extracts. Merkle's two 2003 papers are paywalled. The journal versions of MMNRS, Miller–Nies and Rute were not seen, so theorem and section numbers come from preprints.
4. **The agents' build numbers** (7993 jobs for `partial-strategies`, 8214 for `general-bases`) come from their reports. Only the CI run on `ce52fcf` (8234 jobs) was checked directly.

---

## 6. Commands

**Build the paper.**

```sh
cd paper
pdflatex cie2027 && bibtex cie2027 && pdflatex cie2027 && pdflatex cie2027
```

**Rebuild and audit the Lean development.** No Lean file was added or changed for the paper.

```sh
lake exe cache get        # if the cache host is reachable
lake build
lake env lean scripts/AxiomCheckCombined.lean
lake env lean scripts/AxiomCheckPartial.lean
lake env lean audit/MMNRSEmbedding.lean
lake env lean audit/SanityChecks.lean
```

**Print the axioms of every declaration in Tables 1–2 and §8.** Put the following in a scratch file outside the repository, or paste it into a Lean editor with the project open. Every line should print `[propext, Classical.choice, Quot.sound]` or a subset.

For the seven audit declarations (`AuditRepair.MStrategy.toPartial_succeeds`, `AuditRepair.mmnrs_of_partialKLRandom`, `AuditRepair.repairScan_transcript`, `AuditSanity.klRandom_of_partialKLRandom`, `AuditSanity.computable_view_not_random`, `AuditSanity.mlRandom_view_iff`, `AuditSanity.nondegenerate_views`), append `#print axioms` lines to temporary copies of the two audit files and run them with `lake env lean`.

```lean
import KLBase
import KLGen
#print axioms KLBase.General.generalStatement
#print axioms KLBase.partialTotalStatement
#print axioms KLBase.partialKLRandom_iff_klRandom
#print axioms KLBase.combinedStatement
#print axioms KLGen.klRandom_even_or_odd
#print axioms KLGen.exists_klRandom_not_mlRandom
#print axioms KLBase.not_klRandom_of_computable
#print axioms KLBase.not_partialKLRandom_of_computable
#print axioms KLBase.exists_mlRandom
#print axioms KLBase.MLRandom.klRandom_of_neZero
#print axioms KLBase.MLRandom.partialKLRandom
#print axioms KLGen.mlRandom_baseView_iff
#print axioms KLGen.Selection.not_mlRandom_of_comp
#print axioms KLBase.Totalize.exists_strategy_succeeds
#print axioms KLGen.klRandom_baseView_iff
#print axioms KLGen.BlockRespecting.of_dvd
#print axioms KLGen.klRandom_baseView_of_dvd
#print axioms KLGen.BlockSplitting.blockRespectingRandom_even_or_odd
#print axioms KLGen.ResidueConstruction.exists_blockRespectingRandom_residues_not_mlRandom
#print axioms KLBase.sharesBlock_of_not_dvd
#print axioms KLGen.exists_separation_of_not_dvd
#print axioms KLBase.General.milestoneStatement
#print axioms KLBase.PartialScanRule.measure_exceeds_pow_le
#print axioms KLBase.Totalize.strategy
#print axioms KLBase.Totalize.ratio_le_gain
#print axioms KLBase.Totalize.reaches
#print axioms KLBase.Strategy.toPartial_succeeds_iff
#print axioms KLBase.PartialKLRandom.klRandom
#print axioms KLGen.BlockScheduler.not_blockRespectingRandom_of_bets
#print axioms KLGen.AffineAnswer.mass_next_digit_class
#print axioms KLGen.AffineAnswer.mass_next_digit_of_no_rank_drop
#print axioms KLGen.AffineAnswer.mass_next_digit_of_rank_drop
#print axioms KLGen.AffineAnswer.mass_next_digit_of_free
#print axioms KLGen.FairForced.ae_bounded_capital
#print axioms KLBase.Strategy.normalize
#print axioms KLBase.Strategy.normalize_scan
#print axioms KLBase.Strategy.normalize_preserves_success
#print axioms KLBase.Strategy.wagerQ_le_half
#print axioms KLBase.Strategy.wager_sq_le
#print axioms KLGen.ReservedRationalCapital.normalizedFraction_abs_le_half
#print axioms KLGen.ReservedRationalCapital.normalizedFraction_sum
#print axioms KLGen.ReservedRationalCapital.normalizedValue_positive
#print axioms KLGen.ReservedRationalCapital.pathFraction_sq_sum_le
#print axioms KLGen.PoolConstruction.exists_fixed_partitions_computable_pools
#print axioms KLGen.ResiduePools.exists_fixed_partitions_shifted_pools
#print axioms KLGen.BlockRespecting.reads_iff
#print axioms KLGen.ResidueDescription.not_mlRandom_sel_of_blocks
#print axioms KLGen.ConfinedStageConstruction.exists_sequence
#print axioms KLGen.StageEstimates.ae_summable_forcedWager
#print axioms KLGen.BlockRandomness.ae_not_succeeds
#print axioms KLGen.BlockProduct.ae_all_blocks
#print axioms KLBase.mainStatement
#print axioms KLBase.milestoneStatement
#print axioms KLBase.mainStatementPartial
#print axioms KLBase.binaryPartialTotalStatement
#print axioms KLGen.general_klRandom_iff
#print axioms KLGen.general_mlRandom_iff
```
