# Authors' checklist for `cie2027.tex`

This document lists everything that the authors, Jaden Torres and Bjørn Kjos-Hanssen, should check before the paper is submitted to Computability in Europe (CiE) 2027, whose proceedings appear in Springer's Lecture Notes in Computer Science (LNCS), and before it is posted to arXiv. It is organized as follows:

- Section 1 records the build status and the page counts.
- Section 2 lists the placeholders and personal details that remain to be completed or confirmed.
- Section 3 lists the judgment calls made in the draft, which the authors should confirm or change.
- Section 4 describes, reference by reference, how each citation was verified and what remains to be checked.
- Section 5 lists the claims in the paper that the authors should check, including the correspondence between the paper and the Lean development.
- Section 6 lists what could not be verified.
- Section 7 gives the commands that reproduce the checks.

---

## 1. Build status and page counts

**Compilation.** The source compiles with `pdflatex`, followed by `bibtex` and two further runs of `pdflatex`, using `llncs.cls` version 2.24 from TeX Live 2023 (package `texlive-publishers`). The log contains no errors, no undefined references or citations, and no overfull or underfull boxes. The only warning is the message "Unable to redefine math accent \vec" from the package `amsmath`; `llncs.cls` triggers it, and it does not affect the output.

**Page counts.** The PDF has 26 pages.

- The main text, including the references, occupies pages 1 to 13. The list of references begins on page 12 and ends on page 13, so the main text is within the 15-page limit of CiE 2027.
- The appendix (Appendices A to F) begins on a new page after the references and occupies pages 14 to 26, that is, 13 pages.

**Files.** The deliverables are the following files on the branch `paper` of the repository `jadentorres52/klr-pow2-bases`:

| File | Content |
|---|---|
| `paper/cie2027.tex` | The LaTeX source, including the appendix. |
| `paper/cie2027.bib` | The bibliography database. |
| `paper/cie2027.bbl` | The processed bibliography, committed so that arXiv can compile the source without running BibTeX. |
| `paper/cie2027.pdf` | The compiled paper. |
| `paper/WALKTHROUGH.md` | A plain-language guide to every proof. |
| `paper/AUTHORS-CHECKLIST.md` | This checklist. |

**Citations marked as needed.** The marker `[CITATION NEEDED]` does not occur in the paper, because every cited statement was located either in its source or in a bibliographic record. Section 6 lists the places where a source could be read only in part, or only through a web-fetch tool that returns extracts of a page rather than its full text.

---

## 2. Placeholders and personal details

**The first author.** The title page names Jaden Torres as the first author, with the affiliation "Harvard University, Cambridge, MA 02138, USA" and the e-mail address `jadentorres@college.harvard.edu`. Bjørn Kjos-Hanssen is named as the second author, and the running head reads "J. Torres and B. Kjos-Hanssen". Two details were added that the first author did not supply:

- The city, postal code and country "Cambridge, MA 02138, USA" were added because LNCS asks for the location of each institution. They can be removed if the first author prefers.
- No ORCID iD is given for the first author. One can be added with the command `\orcidID{…}` after his name.

The following items remain to be completed or confirmed.

1. **AI-use placeholder.** The paragraph "Use of generative AI" in Section 1 contains the placeholder `[AI system and model]`. The authors should insert the name of the system and the model, and settle the final wording of the paragraph (see item 3.10).
2. **Disclosure of Interests.** The block "Disclosure of Interests" at the end of the main text states that the authors have no competing interests. The authors should confirm or change this statement. LNCS requires the block in the camera-ready version.
3. **Kjos-Hanssen's details.** Bjørn Kjos-Hanssen should confirm his affiliation, his e-mail address and his ORCID iD. The paper gives:
   - the affiliation "Department of Mathematics, University of Hawai‘i at Mānoa, Honolulu, HI 96822, USA";
   - the e-mail address `bjoernkh@hawaii.edu`, taken from his department's web page;
   - the ORCID iD 0000-0002-6199-1755, which is linked from his arXiv author page and also listed on csauthors.net.

   His 2022 preprint arXiv:2204.13297 printed a different ORCID iD and e-mail address:
   - the ORCID iD 0000-0002-1825-0097, which is ORCID's demonstration record for the fictitious researcher Josiah Carberry and was therefore not used;
   - the e-mail address `bjoern.kjos-hanssen@hawaii.edu`.

---

## 3. Decisions for the authors

Each item states what the draft currently does and what the authors must decide.

**3.1. Title.** The draft is titled "Kolmogorov–Loveland Randomness in Multiplicatively Dependent Bases". The authors should confirm or change the title.

**3.2. The scope of Theorem 1 and Remark 2.** Theorem 1 is stated for sequences X ∈ [r]^ω and their views V_a X, exactly as the Lean statement `GeneralStatement` is. Remark 2 contains two arguments that are not formalized:

- a proof that two multiplicatively dependent bases are powers of a common base r;
- a translation of Theorem 1 from sequences to real numbers. It uses the fact that r-adic rationals have computable expansions, which are not KL random.

The remark states explicitly that the translation is not formalized. Because Question 11.9 is phrased for real numbers, the remark is what makes the claim "we answer Question 11.9" precise. The authors should decide whether to keep Remark 2 as it stands, shorten it, remove it, or have it formalized.

**3.3. The claim to answer Question 11.9 for multiplicatively dependent bases.** For bases b = r^a and b′ = r^c, the condition "b′ is a power of b" holds exactly when a divides c. Theorem 1 therefore gives the answer "yes" to Question 11.9 for every multiplicatively dependent pair. The paper makes no claim about multiplicatively independent pairs. The authors should confirm this phrasing.

**3.4. Numbering.** The class option `envcountsame` numbers all theorem-like environments with one counter. The results are therefore numbered Theorem 1, Remark 2, Theorems 3 to 6, Definitions 7 to 10, and so on up to Lemma 31. All cross-references use `\ref`, so the option can be removed without any other change.

**3.5. Notation.** The paper uses the following notation, which the authors may wish to change:

- KL_q for KL randomness with total strategies over the alphabet [q];
- PKL_q for KL randomness with partial strategies over [q];
- ML_q for ML randomness over [q];
- V_a for base views;
- sel_{M,ρ} for selections;
- E_c and O_c for the even and odd c-blocks;
- BR_a(X) for the statement that no a-block-respecting strategy succeeds on X.

**3.6. The attribution of the binary partial/total theorem to Merkle.** The paper cites five sources for the binary theorem, each for what it says:

1. Merkle, Miller, Nies, Reimann and Stephan (MMNRS) attribute the theorem to Merkle and cite Merkle's 2003 paper in the Journal of Symbolic Logic (JSL). This was checked in the remark after Definition 4 of a 2005 preprint version.
2. Bienvenu's thesis sketches the argument in Remark 1.7.7 on page 35, attributes it to Merkle, and refers to its reference [45], which is the JSL paper.
3. Kjos-Hanssen's Remark 2.3 states the binary result and cites his references [9], the JSL paper, and [10], MMNRS.
4. Section 9.1 of Rute's preprint (arXiv version 4) states that Merkle showed that partial KL randomness is the same as KL randomness, citing Rute's reference [29], whose entry was not seen.
5. Miller and Nies (§6, after Definition 6.1) cite Merkle's 2003 paper in the proceedings of the IEEE Conference on Computational Complexity (CCC).

Both Merkle papers are behind paywalls, so it was not verified which of them contains the proof. Three of the five sources point to the JSL paper, including MMNRS, of which Merkle is a coauthor. The authors should decide whether to keep the citation of the CCC paper.

**3.7. Claims of novelty.** The draft presents three things as new:

- Theorem 14. Section 3 says that "two things are new here": the alphabet is arbitrary, and the capital is real-valued and only approximable.
- Theorems 5 and 6. The introduction says that "two ingredients of the proof hold for every finite alphabet".
- The r-ary changes listed as items (1) to (6) in Section 6.

Searches on 7 and 10 December 2026 found no treatment of any of these:

- partial versus total strategies over more than two letters;
- the splitting theorem over more than two letters;
- an r-ary Liu–Meng construction.

The paper does not use the word "first". The authors may wish to confirm novelty with experts such as Merkle, Bienvenu, Miller or Nies before submission.

**3.8. The stage construction in Appendix E.** The paragraph "The stage construction" in Appendix E is a structured outline of Sections 4 to 6 of Liu and Meng's paper, with the r-ary changes; it is not a self-contained proof.

- *Changed ingredients.* Every ingredient that changes over r letters has a full proof in the appendix (Lemmas 27 to 31).
- *Unchanged ingredients.* These are cited to Liu and Meng: the pool lemma (their Lemma 3), the sparse-candidate lemma (their Lemma 4), the estimates (6) to (11), and the description bound. All of them are formalized for the alphabet [r].
- *Why the paragraph is not a numbered result.* Lean has no single declaration for it. The paragraph corresponds to the combination of four declarations:
  - `KLGen.ConfinedStageConstruction.exists_sequence`;
  - `KLGen.StageEstimates.ae_summable_forcedWager`;
  - `KLGen.BlockRandomness.ae_not_succeeds`;
  - `KLGen.BlockProduct.ae_all_blocks`.

The authors should decide whether this level of detail is sufficient for the programme committee.

**3.9. The remark at the end of Section 3 on MMNRS strategies.**

- *The formalized direction.* The audit proves in Lean, in the file `audit/MMNRSEmbedding.lean`, that every binary strategy in the sense of MMNRS with rational stakes yields one of our partial strategies that succeeds on at least the same sequences. Hence PKL_2(Y) implies KL randomness of Y in the sense of MMNRS.
- *The informal converse.* By Liu and Meng's Lemma 2, every total strategy can be replaced by one with the same scan rule and positive rational capital, and the stakes of such a strategy form a stake function in the sense of MMNRS. This converse is not formalized, and the text says so.

The authors should decide whether to keep the converse, remove it, or have it formalized.

**3.10. The paragraph on the use of generative AI.** The paragraph is written in our own words.

- *Model.* It follows the structure of the section "Use of generative AI" in Liu and Meng's paper. That section names the model, states that the model was used to construct the measure and develop the proof and to draft and revise the manuscript, and states that the authors take responsibility.
- *Content.* The draft states that the AI system found the proofs, wrote the Lean formalization and drafted the manuscript; that the formalization was checked by the Lean kernel and independently audited; and that the authors take full responsibility.

Two sentences go beyond the brief and should be confirmed:

1. The first says that the klr library was also developed with AI agents, as recorded in its repository. Kjos-Hanssen's acknowledgements state that his proofs were sketched by Claude Fable 5.2 and ChatGPT 6 Pro and formalized in Lean by ChatGPT.
2. The second describes the audit as having replayed the proofs with `leanchecker` and with the independent kernel nanoda. This description comes from the brief alone (see item 6.1).

**3.11. The repository reference.** The paper cites commit `ce52fcf54ccd` of the branch `main`, which contains every Lean file that the paper uses. Both continuous-integration checks, "lean" and "comparator", succeeded on this commit, as reported by the GitHub API.

- The tag `v1-audited` exists only in an earlier local clone, because the git proxy refused to push it.
- No tag was created for this paper.
- If the authors create a release tag at `ce52fcf` (for example `cie2027`), the commit should be replaced by the tag in Section 8 and in the entry `repo` of the bibliography.

**3.12. The placement of the tables.**

- Table 1, which maps the main results to their Lean names, is in Section 8.
- Table 2, which maps the appendix results and the audit's results to their Lean names, is in Appendix F and floats to the last page.

The authors may move either table.

**3.13. Fonts and layout.** Three settings affect fonts and line breaking:

- The package `lmodern` is loaded so that the T1-encoded fonts are scalable, which the package `microtype` requires.
- The settings `\emergencystretch=2em` and a slightly stretchable `\Urlmuskip` allow long Lean names to break across lines.
- Lean names are typeset with the command `\lean{…}`, defined with the package `url`, which permits line breaks at `.`, `_`, `/` and `-`.

Springer's production staff may prefer to remove these settings. The source compiles without them, possibly with some overfull lines.

**3.14. The open questions.** Section 9 lists three questions:

1. whether KL randomness in one of two multiplicatively independent bases, such as 2 and 3, implies KL randomness in the other;
2. whether the general splitting theorem, for an arbitrary computable infinite and coinfinite set, holds over q > 2 letters. The draft says that we expect the method to extend but have checked only the even/odd case.
3. how complex a sequence must be that is KL random in base r^a but not in base r^c. The question is posed by analogy with Kjos-Hanssen's Theorem 1.4, which gives a binary sequence that is KL random, is not ML random, and is computable in ∅^(5).

The authors may add, remove or rephrase questions.

**3.15. Liu and Meng's L² argument.** Liu and Meng bound the capital by an L² martingale argument. The paper, like the formalization, uses the factorization of Lemma 28 instead, and says so in Section 8 under "Departures from the written proofs". The authors should confirm that they are content with this route.

**3.16. The proof of Lemma 29.** The paper proves that damping preserves success using the inequality log(1 + x) ≤ x − x²/4 on (−1, 1). The formal proof in klr (`Klr.normalization_preserves_unbounded_capital`) uses a coefficient 1/6 in a corresponding estimate. A LaTeX comment in the source records the difference.

**3.17. The route to Theorem 6.** The paper derives Theorem 6 (KL randomness differs from ML randomness over [r]) from Lemma 31 with M = 1 and ρ = 0. The Lean proof uses the unconfined construction (`KLGen.StageConstruction` and `KLGen.StageRecursion`) together with the description test for the whole sequence, which is the test of Lemma 31 in the case M = 1. A LaTeX comment records this difference.

**3.18. The description of Kjos-Hanssen's Remark 11.7.** Kjos-Hanssen writes that, for every k ≥ 2, the same method should give a real number that is KL random in base 2^k but not in base 2, and he notes that this case is not formalized. The paper therefore says that he "indicates how the same method should separate base 2^k from base 2"; it does not say that he proved the separation. The second author should confirm this description of his remark.

**3.19. Nies's question.** Following Section 1 of Kjos-Hanssen's paper, the paper states that whether KL randomness is base invariant was a question of Nies, recorded as open in Section 9 of Rute's paper. The authors should decide whether to cite an original source for Nies's question.

**3.20. Rute's section numbers.** The section numbers cited from Rute's paper (Sections 9 and 9.1) are those of arXiv:1203.5535v4, and the bibliography entry says so. The journal version in Mathematical Logic Quarterly 62 (2016) was not seen. The authors should either check the section numbers against the journal version or cite the arXiv version instead.

---

## 4. Citations: how each was verified

Four sources were read on 10 December 2026 through a web-fetch tool that answers questions about a page and returns extracts, rather than displaying the full text:

- Kjos-Hanssen's paper;
- Liu and Meng's paper;
- Rute's preprint;
- Bienvenu's thesis.

The authors should read the cited passages themselves before submission.

**4.1. LiuMeng2026.** C. Liu and B. Meng, "Separating Kolmogorov–Loveland randomness from Martin-Löf randomness", arXiv:2611.31004, version 1, 23 November 2026.

- *Checked on the arXiv abstract page:* the title, the authors and the date.
- *Checked in the arXiv PDF:*
  - Section 2 defines strategies with total computable scan rules and uniformly computable nonnegative fair capital.
  - Lemma 2 gives, for every strategy, a strategy that has the same scan rule and positive rational capital with initial value 1, whose wager fractions have squares summing to at most 1/2 along every transcript, and which succeeds wherever the original does.
  - Lemma 3 is the pool lemma, with a rational τ ∈ (0, 1). The formal version has τ < 1/4, and the paper says that it uses "the form formalized in klr".
  - Lemma 4 uses the parameters M = r⁸, m = r² and J = M³.
  - Section 3 treats affine constraints and the test.
  - Section 4 prepares the construction (Lemmas 2 to 4).
  - Section 5 contains the stage construction with conditions (6) to (9), the choice of horizon and syndrome, and the description bound.
  - Section 6 contains the measure, the estimates (10) and (11), and the bound on the capital, which uses an L² martingale argument.
  - The paper has a section "Use of generative AI".
- *Still to do:* nothing remains to be checked beyond reading the cited passages directly.

**4.2. KjosHanssen2026.** B. Kjos-Hanssen, "Base dependence and lowness for Kolmogorov–Loveland randomness", arXiv:2611.39150, version 1, 28 November 2026.

- *Checked on the arXiv abstract page:* the title, the author and the date.
- *Checked in the arXiv HTML version:*
  - Theorem 1.1: there is a real number that is KL random in base 4 but not in base 2.
  - Proposition 1.2: KL randomness in base b implies KL randomness in base b^k.
  - Theorem 1.4: there is a sequence that is KL random, is not ML random, and is computable in ∅^(5).
  - Section 1:
    - ML randomness, computable randomness and Schnorr randomness are base invariant, the case of computable randomness being a theorem of Brattka, Miller and Nies;
    - the base invariance of KL randomness is a question of Nies, recorded as open in Section 9 of Rute's paper.
  - Section 2: the definition of base-b strategies, which agrees with Definition 8 of our paper.
  - Remark 2.3:
    - partial and total strategies agree in base 2, citing Merkle's JSL paper and MMNRS;
    - partial strategies in base 4 are not treated.
  - Theorem 3.1: the splitting theorem, attributed to Theorem 12 of MMNRS.
  - Remark 11.7.
  - Remark 11.8: for bases 4 and 8, the bits are grouped in sixes, and the pairs of bits b1, b2 and b2, b3 are constrained; the argument requires Theorem 3.1 over a four- or eight-letter alphabet.
  - Question 11.9 and Remark 11.10.
  - The bibliography entry for klr.
- *Still to do:* the paper paraphrases all of these, and the authors, in particular the second author, should compare the paraphrases with the original text.

**4.3. klr.** B. Kjos-Hanssen, "klr: a Lean formalization of Kolmogorov–Loveland versus Martin-Löf randomness, base-four non-invariance, and effective degree bounds", GitHub repository, commit 4fbf830, 28 November 2026.

- *Title:* taken verbatim from reference [6] of Kjos-Hanssen's paper.
- *Checked in the repository, cloned at commit 4fbf830:*
  - it formalizes the Liu–Meng separation;
  - it contains the binary totalization of partial strategies with rational wagers (`docs/miller-nies.md`);
  - it contains the stage construction with a coordinate restriction on each stage;
  - it contains the base-four result;
  - its file `formalization.yaml` records that it was developed with AI agents.

**4.4. MMNRS2006.** W. Merkle, J. S. Miller, A. Nies, J. Reimann and F. Stephan, "Kolmogorov–Loveland randomness and stochasticity", Annals of Pure and Applied Logic 138(1–3) (2006) 183–210.

- *Bibliographic data:* these agree with reference [10] of Kjos-Hanssen and reference [47] of Bienvenu.
- *Content, checked in a 2005 preprint version and in the STACS 2005 version:*
  - The remark after Definition 4 states that partial and total strategies give the same KL randomness, and cites Merkle's JSL paper.
  - Theorem 12 is the splitting theorem. Kjos-Hanssen also cites it as "[10, Theorem 12]".
  - Section 2 defines scan rules and stake functions with values in [0, 2].
- *Still to do:* check the numbering of the remark, of Definition 4 and of Section 2 in the journal version.

**4.5. Merkle2003jsl.** W. Merkle, "The Kolmogorov–Loveland stochastic sequences are not closed under selecting subsequences", Journal of Symbolic Logic 68(4) (2003) 1362–1376, DOI 10.2178/jsl/1067620192.

- *Bibliographic data:* checked against the records of Project Euclid and Cambridge Core; these agree with reference [45] of Bienvenu and reference [9] of Kjos-Hanssen.
- *Content:* the paper itself could not be read, because it is behind a paywall.
- *Use in our paper:* it is cited as the source to which MMNRS, Bienvenu and Kjos-Hanssen attribute the binary theorem.

**4.6. Merkle2003ccc.** W. Merkle, "The complexity of stochastic sequences", Proceedings of the 18th Annual IEEE Conference on Computational Complexity (CCC 2003), IEEE Computer Society, pages 230–235.

- *Bibliographic data:* the pages, the venue and the publisher agree with reference [44] of Bienvenu.
- *Content:* the paper itself could not be read. Its journal version (Journal of Computer and System Sciences 74(3) (2008) 350–357) has an abstract that does not mention KL randomness.
- *Use in our paper:* it is cited only because Miller and Nies cite it for the binary theorem.

**4.7. MillerNies2006.** J. S. Miller and A. Nies, "Randomness and computability: open questions", Bulletin of Symbolic Logic 12(3) (2006) 390–410.

- *Bibliographic data:* these agree with reference [11] of Kjos-Hanssen.
- *Content, checked in a preprint copy:* after Definition 6.1 in Section 6, the text states that a partial strategy can be replaced by two total strategies, which can even be taken primitive recursive, and it cites Merkle's CCC paper.
- *Still to do:* check the section and definition numbers in the journal version.

**4.8. Bienvenu2008.** L. Bienvenu, "Caractérisations de l'aléatoire par les jeux : imprédictibilité et stochasticité", PhD thesis, Université de Provence, 2008.

- *Title page (PDF on labri.fr):* it shows the title, the university and the date of the defence, 4 April 2008.
- *Remark 1.7.7, page 35:* it states that allowing partial computable strategies does not change KL randomness, sketches the argument by parity, attributes it to Merkle, and refers to reference [45], which is Merkle's JSL paper.

**4.9. Rute2016.** J. Rute, "Computable randomness and betting for computable probability spaces", Mathematical Logic Quarterly 62(4–5) (2016) 335–366, DOI 10.1002/malq.201200089.

- *Journal data:* checked against the publisher's record.
- *Content, checked in arXiv:1203.5535v4 (22 April 2015):*
  - Section 9 states that it is not even known whether KL randomness is base invariant.
  - Section 9.1 states that Merkle showed that partial KL randomness is the same as KL randomness.
- *Section numbers:* the bibliography entry notes that they are those of the arXiv version; see item 3.20.

**4.10. MSU1998.** A. A. Muchnik, A. L. Semenov and V. A. Uspensky, "Mathematical metaphysics of randomness", Theoretical Computer Science 207(2) (1998) 263–317.

- *Bibliographic data:* these agree with reference [4] of Liu and Meng and with other reference lists.
- *Use in our paper:* it is cited for the notion of KL randomness and for the fact that every ML random sequence is KL random.
- *Not verified:* these attributions are standard, but they were not checked in the paper itself, which was not accessed.

**4.11. MartinLof1966.** P. Martin-Löf, "The definition of random sequences", Information and Control 9 (1966) 602–619. The bibliographic data agree with reference [1] of Liu and Meng.

**4.12. DowneyHirschfeldt2010.** R. G. Downey and D. R. Hirschfeldt, *Algorithmic Randomness and Complexity*, Springer, 2010. The bibliographic data were checked against the records of the publisher and of dblp. The book is cited only as general background for the question whether KL randomness equals ML randomness.

**4.13. Lean4.** L. de Moura and S. Ullrich, "The Lean 4 theorem prover and programming language", CADE 28, LNCS 12699, Springer, 2021, pages 625–635, DOI 10.1007/978-3-030-79876-5_37. The bibliographic data were checked against the publisher's record.

**4.14. Mathlib.** The mathlib Community, "The Lean mathematical library", CPP 2020, ACM, pages 367–381, DOI 10.1145/3372885.3373824. The bibliographic data were checked against the arXiv record 1910.09336 and the ACM DOI.

**4.15. nanoda.** C. Bailey, "nanoda_lib: an external type checker for Lean 4", GitHub repository `ammkrn/nanoda_lib`.

- The repository has no formal publication.
- The title of the entry consists of the repository's name followed by the description in its README, which calls it "an external type checker for the Lean 4 programming language and theorem prover".
- The author is Chris Bailey (GitHub user `ammkrn`).
- The entry has no year.

**4.16. repo.** This repository, `https://github.com/jadentorres52/klr-pow2-bases`, commit `ce52fcf`. See item 3.11.

**Searches for related work.** As the brief required, searches were run on 7 and 10 December 2026 for two kinds of work.

- *Work after 28 November 2026 on the base invariance of KL randomness.* The search found nothing besides Kjos-Hanssen's paper.
- *Earlier proofs that partial and total strategies agree over finite alphabets.* The search found only the binary results cited above. Two further papers state the binary result with a citation; they were not cited, and the entries they cite were not checked:
  - Bienvenu, Hölzl, Kräling and Merkle, "Separations of non-monotonic randomness notions" (arXiv:0907.2324);
  - "Kolmogorov-Loveland betting strategies lose the Betting game on open sets" (arXiv:2403.19817).

---

## 5. Claims to check

### 5.1. The correspondence between the paper and the Lean development

**How the correspondence was checked.** A script that parses the namespaces of `KLBase`, `KLGen` and `audit` confirmed that the following names are declared in the sources exactly as written:

- every one of the 62 Lean names in Tables 1 and 2;
- the two names cited in the text of Section 8, `KLGen.general_klRandom_iff` and `KLGen.general_mlRandom_iff`.

Each statement in the paper was also compared by hand with the corresponding Lean statement.

**Hypotheses.** The hypotheses of the paper are those of Lean:

- the hypothesis r ≥ 1 in the paper corresponds to the Lean hypothesis `NeZero r`;
- the hypothesis a ≥ 1 corresponds to `0 < a`.

The following table lists the correspondence. Its last column records the points that deserve attention.

| Result in the paper | Lean declaration | Remark |
|---|---|---|
| Theorem 1 | `KLBase.General.generalStatement` | The statement is exactly `GeneralStatement`. |
| Theorem 3 | `KLBase.partialTotalStatement` | The statement assumes q ≥ 2, as the frozen statement does. `KLBase.partialKLRandom_iff_klRandom` also covers q = 0 and q = 1. |
| Theorem 4 | `KLBase.combinedStatement` | The statement is exactly `CombinedStatement`. |
| Theorem 5 | `KLGen.klRandom_even_or_odd` | The hypotheses are r ≥ 1 and c ≥ 1. |
| Theorem 6 | `KLGen.exists_klRandom_not_mlRandom` | The hypothesis is r ≥ 2. |
| Proposition 11 | five declarations listed in Table 1 | Part (a) assumes q ≥ 2; part (b) assumes q ≥ 1. |
| Proposition 12 | `KLGen.mlRandom_baseView_iff` | The hypotheses are r ≥ 1 and a ≥ 1. |
| Lemma 13 | `KLGen.Selection.not_mlRandom_of_comp` | The selection function is computable and strictly increasing. |
| Theorem 14 | `KLBase.Totalize.exists_strategy_succeeds` | Lean also proves that the scheduler's scan rule and capital are primitive recursive (`primrec_query`, `primrec_rationalCapital`). |
| Theorem 16 | `KLGen.klRandom_baseView_iff` | The hypotheses are r ≥ 1 and a ≥ 1. |
| Proposition 17 | `KLGen.BlockRespecting.of_dvd` and `KLGen.klRandom_baseView_of_dvd` | The first declaration assumes c ≥ 1 and that a divides c; the second also assumes a ≥ 1. |
| Theorem 18 | `KLGen.BlockSplitting.blockRespectingRandom_even_or_odd` | The hypotheses are r ≥ 1 and c ≥ 1. |
| Theorem 19 | `KLGen.ResidueConstruction.exists_blockRespectingRandom_residues_not_mlRandom` | The prime used is `Nat.minFac r`. |
| Lemma 20 | `KLBase.sharesBlock_of_not_dvd` | The hypotheses are a ≥ 1, c ≥ 1, and that a does not divide c. |
| Theorem 21 | `KLGen.exists_separation_of_not_dvd` | The hypotheses are r ≥ 2, a ≥ 1, c ≥ 1, and that a does not divide c. |
| Corollary 22 | `KLBase.General.milestoneStatement` | The statement concerns bases 9 and 27. |
| Lemma 23 | `KLBase.PartialScanRule.measure_exceeds_pow_le` | The scan rule may be partial. |
| Lemmas 24 and 25 | `KLBase.Totalize.ratio_le_gain` and `KLBase.Totalize.reaches` | These are stated for the scheduler `KLBase.Totalize.strategy`. |
| Lemma 26 | `KLGen.BlockScheduler.not_blockRespectingRandom_of_bets` | The Boolean parameter `side` of the Lean statement selects which half is the target, as the choice of (B, A) does in the paper; the other hypotheses are those of the paper. |
| Lemma 27 | `KLGen.AffineAnswer.mass_next_digit_class`, `…_of_no_rank_drop`, `…_of_rank_drop` and `…_of_free` | Only part (b) assumes disjoint supports, as in Lean. |
| Lemma 28 | `KLGen.FairForced.ae_bounded_capital` | The summability of the forced stakes is assumed almost surely, as in the paper. |
| Lemma 29 | `KLBase.Strategy.normalize` and eight related declarations | These are listed in Table 2. |
| Lemma 30 | `KLGen.ResiduePools.exists_fixed_partitions_shifted_pools`, with `KLGen.BlockRespecting.reads_iff` | The parameter τ lies in (0, 1/4), as in Lean. |
| Lemma 31 | `KLGen.ResidueDescription.not_mlRandom_sel_of_blocks` | The hypotheses are those of the paper: ρ < M, st(n) ≥ n, the confinement of the blocks B_{st(n)}, a short description of every block, and membership of X in every block's event. |

**What is not a single Lean declaration.** Three parts of the paper are not single Lean declarations, and the paper says so in each case:

- Remark 2;
- the converse remark at the end of Section 3;
- the paragraph on the stage construction.

### 5.2. Facts about the formalization, checked on commit `ce52fcf`

**Size.**

| Library | Files | Lines |
|---|---|---|
| `KLBase` | 26 | 6530 |
| `KLGen` | 116 | 23320 |
| `KLGen/LM` (part of `KLGen`) | 99 | 18781 |
| `audit` | 2 | 767 |

**Versions.** The development uses Lean 4.36.0 and Mathlib v4.36.0 (revision `fc4f59e5`), as recorded in the files `lean-toolchain` and `lake-manifest.json`.

**Libraries.** The command `lake build` builds the default targets `Klr`, `KLBase` and `KLGen`, as declared in `lakefile.toml`.

**Statement files.** The imports of the statement files are as described in Section 8:

- `StatementGeneral` imports only Mathlib.
- `StatementPartial` imports Mathlib and `KLBase.Statement`, which imports only Mathlib.
- `StatementCombined` imports `StatementPartial` and `StatementGeneral`.

**Forbidden constructs.** None of the constructs `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe` and `axiom` occurs in `Klr`, `KLBase`, `KLGen` or `audit`. The word "admit" occurs only in English comments. The file `Challenge.lean` contains two deliberate `sorry`s, which are Palomar statement templates; the proved libraries do not import it.

**Continuous integration.** The log of the "lean" job on `ce52fcf` shows the following:

- *Build:* the line "Build completed successfully (8234 jobs)", with no warning that a declaration uses `sorry`.
- *Axiom audit:* the CI audit reports that it "audited 5669 declaration(s) under 'Klr'" and that all are within the allowlist `[propext, Classical.choice, Quot.sound]`. This audit covers only the namespace `Klr`.
- *Kernel checks:* the CI does not run `leanchecker` or nanoda. Both are switched off in the configuration of `lean-action`, and the corresponding steps are skipped.
- *Comparator job:* the separate job "comparator" replays, with nanoda and con-ron, only klr's binary statements `PalomarKlr.separation` and `PalomarKlr.strict_inclusion`, not the theorems of this paper.

**The axiom check.** The agents' reports state that `#print axioms` prints `[propext, Classical.choice, Quot.sound]` for the main theorems and their components; the scripts are `scripts/AxiomCheck*.lean`. Section 8 infers, from the absence of forbidden constructs, that no other axiom can occur in any declaration of Tables 1 and 2. This is an inference, not the result of running `#print axioms` on every entry; Section 7 shows how to run it on every entry.

**The audit's files.** The two audit files prove the following:

- partial strategies that are undefined at some history along a sequence never succeed on it (the theorems `not_succeeds_of_*`);
- computable sequences and their views are not KL random;
- freshness on unreachable histories restricts nothing (`repairScan_transcript`);
- the embedding of the MMNRS strategies.

The file `audit/MMNRSEmbedding.lean` states that it audits commit `590f256` (branch `combined`).

### 5.3. Claims about other papers

The following claims paraphrase other papers, and the authors should compare them with the sources.

**Section 1, about Kjos-Hanssen's paper.** The section paraphrases:

- his Theorem 1.1, Proposition 1.2 and Theorem 1.4;
- his Remarks 2.3, 11.7, 11.8 and 11.10, and his Question 11.9;
- his Section 1, on base invariance and on Nies's question;
- his method, in which the parity constraints are placed alternately in the even and in the odd half.

**Section 6, about Liu and Meng's paper.** The section describes:

- fair and forced bits;
- the normalization of strategies;
- pools whose positions each strategy either reads with high probability or misses in large numbers;
- sparse candidate systems;
- the estimates (6) to (11);
- descriptions whose length is about half the rank;
- the fixed program at each stage, which recomputes the choices from the rank, a candidate index and bounded advice.

**Section 3, about MMNRS.** The section describes their definitions: a partial scan rule, a stake function with values in [0, 2], and the convention that the run is undefined when the scan rule or the stake function is undefined.

### 5.4. Mathematical points that deserve a second reading

All proofs in the paper were rechecked line by line. The following points are the most delicate:

- **Lemma 24:** the inequality ℓ_e ≥ w(σe) − 2δ, and the use of the bound w ≥ 1/2.
- **Lemma 25:** the inequality (1/2 + 2x)(1 − x) ≥ 1/2 + x for x ≤ 1/4.
- **Theorem 18:**
  - the cutoff κ(n) = r(n + 1) + n + 6;
  - the tail bound r^(n+1)·2^(−κ(n)−1) ≤ 2^(−n−6);
  - the reserve of 15/32.
- **Lemma 26:**
  - the case C = 0, in which the requested fractions are now defined to be 0;
  - the progress argument.
- **Lemma 29:**
  - the inequalities log(1 + x) ≤ x − x²/4 on (−1, 1) and log(1 + h) ≥ h − h² on [−1/2, 1/2];
  - the summation by parts;
  - the treatment of the two cases.

  The proof uses δ ≤ 1, which holds because C₀ = 1.
- **Lemma 30:** the weights 1/2 and 1/4. They give Φ ≥ 3/4 on the residue class and Φ ≤ 1/4 off it.

---

## 6. What could not be verified

**6.1. The audit reports.** The brief states that "the final reports of all agents and both audit reports" are pasted at its end. Both times the brief was sent, it contained only the two agent reports, on partial strategies and on general bases.

Everything that the paper says about the audit therefore comes from the brief and from the audit's own files: that the audit was independent, that it reviewed the definitions and statements, and that it replayed the proofs with `leanchecker` and nanoda. The continuous integration does not run these two checkers for the theorems of this paper (see Section 5.2). The authors should confirm three things:

- which declarations the runs of `leanchecker` and nanoda covered;
- at which commit they were run (the audit file names commit `590f256`);
- whether the auditor was a person or another AI system.

**6.2. A local Lean build.** The build was not repeated on the machine on which the paper was prepared:

- the machine has 2 cores and 7 GB of memory;
- the server that hosts the Mathlib cache is refused by the network proxy.

The paper relies instead on the run of the continuous integration on `ce52fcf` and on the agents' reports.

**6.3. Full texts.** Several sources were not read in full:

- Kjos-Hanssen's and Liu and Meng's papers, Rute's preprint and Bienvenu's thesis were consulted through a web-fetch tool that returns extracts.
- Merkle's two 2003 papers are behind paywalls and were not read.
- The journal versions of MMNRS, Miller–Nies and Rute were not seen, so the theorem and section numbers cited from them come from preprints.

**6.4. The agents' build numbers.** The numbers of build jobs reported by the agents come from their reports alone: 7993 jobs for the branch `partial-strategies` and 8214 jobs for the branch `general-bases`. Only the run of the continuous integration on `ce52fcf`, with 8234 jobs, was checked directly.

---

## 7. Commands

**Building the paper.** The paper is built with the following commands:

```sh
cd paper
pdflatex cie2027 && bibtex cie2027 && pdflatex cie2027 && pdflatex cie2027
```

**Rebuilding and auditing the Lean development.** No Lean file was added or changed for the paper. The development is rebuilt and audited with the following commands:

```sh
lake exe cache get        # if the server that hosts the Mathlib cache is reachable
lake build
lake env lean scripts/AxiomCheckCombined.lean
lake env lean scripts/AxiomCheckPartial.lean
lake env lean audit/MMNRSEmbedding.lean
lake env lean audit/SanityChecks.lean
```

**Printing the axioms of every cited declaration.** To print the axioms of every declaration cited in Tables 1 and 2 and in Section 8, put the following lines in a scratch file outside the repository, or paste them into a Lean editor with the project open. Every line should print `[propext, Classical.choice, Quot.sound]` or a subset of these axioms.

The audit files are not modules that can be imported. For the seven declarations of the audit, append the corresponding `#print axioms` lines to temporary copies of the two audit files and run the copies with `lake env lean`:

- `AuditRepair.MStrategy.toPartial_succeeds`
- `AuditRepair.mmnrs_of_partialKLRandom`
- `AuditRepair.repairScan_transcript`
- `AuditSanity.klRandom_of_partialKLRandom`
- `AuditSanity.computable_view_not_random`
- `AuditSanity.mlRandom_view_iff`
- `AuditSanity.nondegenerate_views`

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
