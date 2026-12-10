# Walkthrough: KL randomness in multiplicatively dependent bases

This is a guide to every proof in `cie2027.tex`. It is written for a reader who knows calculus but has not studied logic or computability theory.

Each part of the paper gets four things:

- what the result says;
- the key idea;
- the steps of the proof;
- questions you are likely to be asked in a talk, with answers.

Numbers such as "Theorem 1" or "Lemma 23" are the numbers used in the paper. Part I explains the background, Part II shows how the results fit together, Part III goes through the proofs, Part IV collects general questions, and Part V suggests a plan for a 20-minute talk.

---

## Part I. Background in plain words

### 1. Sequences of digits and changing the base

A real number between 0 and 1 can be written in any base b ≥ 2 as `0.d₀d₁d₂…`, where each digit is one of 0, 1, …, b−1. The paper mostly works with the infinite list of digits itself. Such a list is called a *sequence* and written X = X(0), X(1), X(2), …. The digits come from the *alphabet* [q] = {0, 1, …, q−1}.

A finite list of digits is a *word*, usually called σ (sigma). The word σe is σ followed by the digit e.

**Changing base by grouping.**

- Every 2 bits make one base-4 digit: 00 → 0, 01 → 1, 10 → 2, 11 → 3.
- Every 3 bits make one base-8 digit.
- In general, every a consecutive base-r digits make one base-rᵃ digit, with the most significant digit first.

The paper calls this regrouped sequence the *base-rᵃ view* and writes it VₐX (Definition 7).

Example: take X = 1 0 1 1 0 1 1 1 0 … in base 2.

- V₂X groups bits in pairs: (10)(11)(01)(11)… = 2, 3, 1, 3, … in base 4.
- V₃X groups bits in threes: (101)(101)(110)… = 5, 5, 6, … in base 8.

If X is the base-r expansion of a real number, then VₐX is the base-rᵃ expansion of the same number.

### 2. Probability on sequences

Imagine each digit is produced by rolling a fair q-sided die, independently.

- The probability that a sequence starts with a given word of length n is q⁻ⁿ.
- The set of sequences that start with σ is the *cylinder* ⟦σ⟧.
- The resulting probability measure is called λ_q.
- A set has *measure zero*, or is *null*, if it has probability 0.
- A statement holds for *almost every* sequence if it fails only on a null set.

### 3. Computable, c.e. and partial

- A function is **computable** if some computer program computes it and always finishes with the right answer.
- A set is **computably enumerable (c.e.)** if some program lists its elements one by one, possibly forever. You can confirm that something is in the set by waiting until it appears. You can never be sure that something will not appear later.
- A **partial computable** function is computed by a program that may run forever on some inputs. **Total** means the program always halts.
- A real number is computable if a program, given n, outputs a fraction within 2⁻ⁿ of it. A function from words to reals is **uniformly computable** if one program does this for all words at once.

### 4. Martin-Löf (ML) randomness: passing all statistical tests

A *test* is a program that, for each level n = 0, 1, 2, …, lists words. The sequences that start with one of the words listed at level n form a set Uₙ, and Uₙ must have probability at most 2⁻ⁿ. A sequence *fails* the test if it lies in every Uₙ.

A sequence is **ML random** if it fails no test (Definition 10). Intuitively, a test is a property of probability zero that a program can certify step by step. Three examples:

- A computable sequence fails a test: list its prefix of length n at level n.
- A binary sequence whose even-numbered bits are all 0 fails a test.
- A sequence whose prefixes can be compressed a lot fails a test.

There are only countably many programs, and each test catches a set of probability zero. So almost every sequence is ML random.

### 5. Betting strategies and Kolmogorov–Loveland (KL) randomness

**The casino picture.** The digits are face-down cards in a row, at positions 0, 1, 2, …. A gambler starts with capital 1 and repeats the following:

1. She chooses a card she has not turned over yet. Her choice may depend on everything she has seen so far. This rule is the *scan rule* π.
2. She bets on its value.
3. She turns the card over.

**Histories and transcripts.** The *history* σ is the list of digits she has seen, in the order she saw them. On a sequence Y her histories are σ₀ (empty), σ₁, σ₂, …, where σₜ₊₁ is σₜ followed by the digit at position π(σₜ). This list is the *transcript*.

**Freshness.** She never turns over the same card twice. Otherwise she could bet on a card she already knows and win for sure.

**Fair bets.** Her capital after history σ is d(σ). Before the next card she splits her capital over the q possible values e, and the average over all values must equal her current capital:

  d(σ0) + d(σ1) + … + d(σ(q−1)) = q·d(σ).

In a coin game, betting x dollars on heads means the capital becomes d+x or d−x, whose average is d. A function d with this property, d ≥ 0 and d(empty) = 1, is a *capital process*. Mathematicians also call it a *martingale*.

**Success.** The gambler *succeeds* on a sequence if her capital is unbounded, so that she can get as rich as she likes.

**KL randomness.** A *strategy* is a computable scan rule together with a uniformly computable capital process (Definition 8). A sequence is **KL random** if no strategy succeeds on it. "Nonmonotonic" means she may read the cards in any order, not just left to right.

**Partial strategies** (Definition 9) may "hang": the program might never say which card to read next, or how to bet. A partial strategy that hangs somewhere along the actual sequence fails on it.

**How the two notions relate.**

- Every ML random sequence is KL random (Proposition 11): a winning gambler would give a test.
- Liu and Meng proved in November 2026 that the converse fails: some KL random sequence is not ML random.

### 6. Base dependence

For ML randomness the base does not matter (Proposition 12). For KL randomness it does. Kjos-Hanssen found a real whose base-4 expansion is KL random while its binary expansion is not.

The reason is that a base-2 gambler can look at the two bits of a base-4 digit separately. A base-4 gambler must take both bits at once. More options make a stronger gambler, and a stronger gambler makes randomness harder to achieve. So:

- **base 2 ⇒ base 4.** Every base-4 gambler can be imitated by a base-2 gambler, so KL random in base 2 implies KL random in base 4.
- **base 4 ⇏ base 2.** The converse fails.

**Question 11.9** (Kjos-Hanssen) asks: exactly when does KL randomness in base b imply KL randomness in base b′? The conjectured answer is: exactly when b′ is a power of b.

### 7. What the paper proves

**Theorem 1 (main theorem).** For r ≥ 2 and a, c ≥ 1, the following are equivalent:

- for every sequence X, if X is KL random in base rᵃ, then X is KL random in base rᶜ;
- a divides c.

| Bases | Exponents | Result |
|---|---|---|
| 4 = 2² and 16 = 2⁴ | 2 divides 4 | base 4 ⇒ base 16 |
| 4 = 2² and 8 = 2³ | 2 ∤ 3 and 3 ∤ 2 | neither implies the other |
| 9 = 3² and 27 = 3³ | 2 ∤ 3 and 3 ∤ 2 | neither implies the other (Corollary 22) |
| r and rᵏ, k ≥ 2 | k ∤ 1 | base rᵏ ⇏ base r |

Two bases b and b′ are **multiplicatively dependent** if bᵐ = b′ⁿ for some m, n ≥ 1. Then both are powers of a common r (Remark 2), so Theorem 1 answers Question 11.9 for every such pair, and the answer is "yes". For other pairs, such as 2 and 3, the question stays open.

**The other main results.**

- **Theorem 3.** Partial and total strategies give the same KL randomness, for every alphabet size q ≥ 2. Merkle proved the binary case.
- **Theorem 4.** Theorem 1 also holds with partial strategies.
- **Theorem 5.** The even/odd splitting theorem holds over alphabets of size rᶜ.
- **Theorem 6.** For every alphabet size r ≥ 2, some KL random sequence is not ML random.

Every theorem, proposition and lemma is proved in Lean, a computer system that checks every step of a proof (Part IV, question 4). Two remarks are not formalized: Remark 2 (reals and dependent bases), and the converse at the end of Section 3 about the strategies of Merkle, Miller, Nies, Reimann and Stephan. The outline of the stage construction in Appendix E is formalized as a combination of several Lean statements rather than a single one.

---

## Part II. How the proofs fit together

```
Theorem 1 (main)
├─ "if a | c":       Proposition 17  ⟵ Theorem 16 (bridge)
└─ "only if a | c":  Theorem 21 (separation)
     ├─ Lemma 20      (arithmetic of positions)
     ├─ Theorem 19    (r-ary Liu–Meng construction)
     │     ⟵ Lemmas 27, 28, 29, 30, 31 and the stage construction
     ├─ Lemma 13      (subsequences of ML random sequences)
     ├─ Theorem 18    (block splitting) ⟵ Lemma 26 (block scheduler)
     └─ Theorem 16    (bridge)

Theorem 3 (partial = total)   ⟵ Theorem 14 (totalization) ⟵ Lemmas 24, 25
Theorem 4 (main, partial)     ⟵ Theorems 1 and 3
Theorem 5 (splitting)         ⟵ Theorems 16, 18 and Proposition 12
Theorem 6 (KL ≠ ML over [r])  ⟵ stage construction, Lemmas 27, 28, 29, 31
Proposition 11 (sanity)       ⟵ Lemma 23 (Ville's inequality)
Corollary 22 (9 and 27)       ⟵ Theorem 21
```

**A two-sentence summary for an audience.**

1. One direction is a simulation: a gambler in base rᶜ is a special gambler in base rᵃ when a divides c.
2. The other direction builds a sequence with hidden linear constraints, placed so that base-rᵃ gamblers cannot exploit them. Base-rᶜ gamblers can exploit them, because both halves of the base-rᶜ expansion become non-random.

---

## Part III. The proofs

### Remark 2: every dependent pair of bases is rᵃ and rᶜ

**Statement.** If bᵐ = b′ⁿ, then b = rᵃ and b′ = rᶜ for a common r ≥ 2. The theorem about sequences also holds for real numbers.

**Key idea.** Compare prime factorizations.

**Steps.**

1. **The common base.** Write g = gcd(m, n). For each prime ℓ, the exponent of ℓ in bᵐ = b′ⁿ gives m·v_ℓ(b) = n·v_ℓ(b′). Dividing by g leaves coprime factors m/g and n/g, so n/g divides v_ℓ(b). Then r = ∏ ℓ^(g·v_ℓ(b)/n) satisfies b = r^(n/g) and b′ = r^(m/g).
   - Example: 16³ = 64² = 2¹². Here r = 4, b = 4², b′ = 4³. One could also use r = 2 with exponents 4 and 6. The answer does not depend on the choice, because "b′ is a power of b" is the same as "a divides c".
2. **From sequences to reals.**
   - If a real has only one base-r expansion X, its base-rᵃ expansion is VₐX.
   - A real with two expansions, like binary 0.0111… = 0.1000…, is an r-adic fraction. All its expansions in all bases rᵃ end in a constant tail, so they are computable and not KL random in any base.
   - So nothing is lost by talking about sequences.

**Likely questions.**

- *Is this remark formalized?* No; the paper says so. The formal theorem is about sequences, exactly as stated in Theorem 1.
- *What does "b′ is a power of b" mean in these terms?* If c = ka, then rᶜ = (rᵃ)ᵏ. Conversely, rᶜ = r^(ak) forces c = ak.

### Proposition 11: the definitions behave as they should

**Statement.**

- (a) A computable sequence is never KL random, with either kind of strategy.
- (b) ML random sequences exist, and they are KL random, with either kind of strategy.

**Part (a), key idea.** If you can compute the next digit, bet everything on it. The scan rule reads positions 0, 1, 2, … in order and puts all the capital on the correct digit, so the capital multiplies by q at every step: 1, q, q², …. Each bet is fair, because the average over all q outcomes of "q·d on the right digit, 0 on the others" is d.

**Part (b), existence.** A test is given by a program, and there are only countably many programs. The set of sequences caught by one test lies in every Uₙ, so it has probability at most 2⁻ⁿ for every n, which means probability 0. A countable union of probability-zero sets has probability zero. So almost every sequence is ML random, and in particular some exist.

**Part (b), ML ⇒ KL, key idea.** Turn a winning gambler into a test. Let Uₘ be the set of sequences on which the gambler's approximate capital at some point exceeds 2ᵐ + 1.

- A program can list Uₘ: simulate the gambler on all histories and wait for the approximations.
- By Ville's inequality (Lemma 23), Uₘ has probability at most 2⁻ᵐ.
- If the gambler succeeds on Y, then Y is in every Uₘ, so Y is not ML random.

Equivalently, ML random sequences defeat every gambler. The approximation (capital > 2ᵐ + 1 instead of > 2ᵐ) leaves room for the error of at most 1 in the approximation used.

**Likely questions.**

- *Why are these sanity checks in the paper?* They show the definitions are not vacuous: random sequences exist, and obviously non-random ones are excluded. This guards against a formal definition that is accidentally empty or trivial. The independent audit added more checks of the same kind.

### Lemma 23: Ville's inequality, even for strategies that may hang

**Statement.** In a fair game starting with capital 1, the probability that the capital *ever* exceeds 2ᵐ is at most 2⁻ᵐ. This holds even if the scan rule is partial.

**Key idea.** It is like Markov's inequality, P(capital ≥ K) ≤ (expected capital)/K. Fairness keeps the expected capital at 1, and we stop at the first time the capital exceeds the threshold.

**Steps.**

1. Let F be the set of "first passage" histories: those where the capital is above 2ᵐ but was not above it at any earlier step. No word in F extends another, because we stop at the first passage.
2. The sequences on which the capital ever exceeds 2ᵐ are those whose transcript passes through a word v in F. The probability of passing through v is q^(−|v|): the gambler has read |v| distinct cards with prescribed values, and different cards are independent fair dice. If the scan program hangs before v, nobody passes through v, which only helps.
3. **Conservation of money.** For any finite set of words, none extending another, the sum of q^(−|v|)·d(v) is at most 1.
   - Fairness says q^(−|u|)·d(u) = Σₑ q^(−|ue|)·d(ue).
   - Replacing a group of sibling words ue by their parent u therefore does not decrease the sum.
   - Fold the tree up repeatedly until only the root remains, which has value 1.
4. Each v in F has d(v) > 2ᵐ. So the total probability Σ_{v∈F} q^(−|v|) is less than 2⁻ᵐ·Σ q^(−|v|)·d(v) ≤ 2⁻ᵐ.

**Likely questions.**

- *Why do you need a version for partial scans?* To prove directly that ML random sequences resist partial strategies (Proposition 11(b)), without going through Theorem 14.
- *Is this a new result?* No. It is the classical inequality of Ville, stated for scans that may hang.

### Proposition 12: ML randomness does not depend on the base

**Statement.** X is ML random in base r if and only if VₐX is ML random in base rᵃ.

**Key idea.** Grouping digits is a one-to-one correspondence that preserves probabilities. A base-rᵃ word u has probability r^(−a|u|), which is exactly the probability of the base-r word unpack(u) obtained by writing out its digits. So tests can be translated in both directions.

**Steps.**

1. **From base rᵃ to base r.** A test in base rᵃ lists words u. List unpack(u) instead. The probabilities are the same, so if X passes all base-r tests, VₐX passes all base-rᵃ tests.
2. **From base r to base rᵃ.** A base-r test may list words whose length is not a multiple of a. For example, with a = 2, the binary word 101 means "first base-4 digit is 2, and the second starts with bit 1", which is not a single base-4 word.
   - The fix is padding. E(n, t) is the set of sequences with some prefix of length at most t listed at level n within t steps of computation. It depends only on the first t digits.
   - List a base-rᵃ word u when the whole cylinder of unpack(u) lies inside E(n, a|u|).
   - Every sequence caught at level n is caught by some u, and the probabilities agree.

**Likely questions.**

- *Why is KL randomness different, if ML randomness is so robust?* Tests only care about which sets are listed. Gamblers care about the *order* in which information arrives and how finely it can be split. Grouping digits changes what a gambler can do.

### Lemma 13: subsequences at computable positions

**Statement.** Let e(0) < e(1) < … be computable positions. If the subsequence W(e(0)), W(e(1)), … is not ML random, then W is not ML random.

**Key idea.** Pull the test back. "The selected subsequence lies in Tₙ" is a test for W. The selected digits are independent fair dice, so the probability of this event equals the probability of Tₙ.

**Steps.**

1. For a word τ, let s(τ) be the word of digits of τ at the positions e(0), e(1), … that fall inside τ.
2. Let Uₙ be the set of sequences starting with some τ such that s(τ) is listed at level n of the old test.
3. Uₙ has the probability of Tₙ.
4. W is in every Uₙ: take τ long enough to contain the selected positions of a listed word.

**Example.** "Every third digit" is a computable selection. If every third digit of W fails a test, then W fails a test.

### Theorem 14 and Theorem 3: partial strategies are no stronger than total ones

**Statement.**

- Theorem 14: if a partial strategy s succeeds on Y, then some total strategy succeeds on Y.
- Theorem 3 follows: the two kinds of KL randomness coincide for every alphabet. Every total strategy is a partial one, so one direction is free.

**The difficulty.** A partial strategy may think forever before saying which card to read next, or how much to bet. A total strategy must always make a move. Two complications come on top of that:

- We do not know in advance whether the partial strategy will ever answer.
- Its capital is a real number known only through approximations, so we cannot copy its bets exactly.

**Key idea (Merkle's trick, for any alphabet).** While waiting, keep busy by reading *filler* cards of one parity, say odd positions, without betting. If the partial strategy later asks for a filler card we already read, we know its value. We feed it to the simulation and read another filler instead. We only bet on positions of the *other* parity, which are never fillers. Every such position is still unread when the partial strategy asks for it, so we can bet on it.

**The schedulers T₀ and T₁.** Fix b ∈ {0, 1}. T_b keeps three things:

- a simulated history σ of the partial strategy;
- a list A of (position, digit) pairs it has read, which acts as a cache;
- a step budget t.

At each step it runs the partial strategy's programs for t steps, asking for the next position and the approximate capitals.

- **Not finished within t steps (case W).** Read a fresh filler of parity 1−b, bet nothing, and increase t.
- **Finished, and the requested position p is new (case F).** Read p, append the digit to σ, and reset t. If p has parity b, bet: the bet copies the partial strategy's bet, computed from the approximations and slightly lowered to be safe. Otherwise bet nothing.
- **Finished, but p was read before as a filler (case C).** Take its digit from the cache, append it to σ, reset t, and read a filler instead.

**Why it works.**

1. **T_b is a total strategy.** It never reads a card twice and never hangs, because the budget makes every step finite. Its bets are fair and nonnegative and its capital is rational. It is even primitive recursive.
2. **It follows the partial strategy.** Along the true sequence the cache is correct. Every partial-strategy step is eventually reached, because the strategy is defined there: once the budget is large enough, its programs finish.
3. **It bets on every position of parity b.** The cached positions are fillers, which have parity 1−b, and the partial strategy never repeats a position.
4. **The gains split by parity.** Put w = (d+1)/2, half the capital held in reserve. The partial strategy's total gain after k steps is the product of the step ratios w(σⱼ₊₁)/w(σⱼ). Split this product into P₀(k), the steps at even positions, and P₁(k), the steps at odd positions. Since P₀(k)·P₁(k) = w(σ_k) is unbounded, one factor is unbounded: if both were at most B, the product would be at most B². T_b collects P_b(k), up to the error discussed next.

**Lemma 24 (each copied bet is nearly as good as the original).**

- Why use w = (d+1)/2: it is always at least 1/2. An absolute error of size δ in the approximation then becomes a *relative* error of at most 4δ.
- The safe estimate ℓₑ lies between w(σe) − 2δ and w(σe).
- After normalizing to make the bet fair, the multiplier on digit e is at least (w(σe)/w(σ))·(1 − 2^(−|σ|−2)).
- The arithmetic: the normalizing sum Σℓ is at most Σ w(σe) = q·w(σ). So the multiplier qℓₑ/Σℓ is at least ℓₑ/w(σ) ≥ (w(σe) − 2δ)/w(σ). Since w(σe) ≥ 1/2, we have 2δ ≤ 4δ·w(σe).

**Lemma 25 (the errors do not add up).**

- The relative errors at step k are factors 1 − 2^(−k−2). Their product over all k stays at least 1/2, because ∏(1 − x_k) ≥ 1 − Σ x_k and Σ_k 2^(−k−2) = 1/2.
- The paper proves the slightly sharper bound P_b(k)·(1/2 + 2^(−k−1)) by induction, using (1/2 + 2x)(1 − x) ≥ 1/2 + x for 0 ≤ x ≤ 1/4. Expand the left side to 1/2 + (3/2)x − 2x² and use 2x² ≤ x/2.
- So T_b's capital is at least half of P_b(k), which is unbounded for the right b.

**Likely questions.**

- *What exactly is new compared with Merkle?* Merkle's theorem is binary. Here the alphabet is arbitrary and the capital is real-valued and only approximable, which is why Lemmas 24 and 25 are needed. We found no published version for larger alphabets.
- *Do T₀ and T₁ depend on the sequence?* No. They are built from the programs of the partial strategy alone. So two fixed total strategies together win wherever the partial strategy wins.
- *Why do we care about partial strategies?* The standard reference (Merkle, Miller, Nies, Reimann and Stephan, 2006) defines KL randomness with partial strategies, while Liu–Meng and Kjos-Hanssen use total ones. Theorem 3 makes the main theorem hold for both definitions (Theorem 4).

### Theorem 16: the bridge between base rᵃ and base r

**Statement.** VₐX is KL random in base rᵃ if and only if no base-r gambler who reads whole aligned blocks of a digits in order succeeds on X.

The paper calls such a gambler *a-block-respecting* (Definition 15). After reading a multiple of a digits, she picks an aligned block (positions ak, …, ak+a−1) and must read all of it, in order, before choosing again.

**Key idea.** Betting on a two-digit number is the same as betting on its tens digit and then on its units digit. A base-rᵃ bet splits into a successive base-r bets, each conditional on the earlier ones.

**Steps.**

1. **From a base-rᵃ gambler to a block-respecting base-r gambler.**
   - To read base-rᵃ digit number k, read base-r positions ak, ak+1, …, ak+a−1 in order.
   - In the middle of a block, set the capital to the *average* of the base-rᵃ capitals over all ways to complete the block.
   - The averages are fair at every digit. At block boundaries they equal the original capital, so the new gambler wins when the old one does.
2. **From a block-respecting base-r gambler to a base-rᵃ gambler.**
   - Look at her only at block boundaries. This is a base-rᵃ gambler: fairness over r choices, iterated a times, gives fairness over rᵃ choices.
   - Inside a block her capital can grow by at most a factor r per digit, even if she bets everything. So at the end of a block it is at most r^(a−1) times the value at the start of the block.
   - Unbounded capital therefore means unbounded capital at block boundaries.

**Likely questions.**

- *Is the simulation new?* No. It is the simulation behind Kjos-Hanssen's Proposition 1.2. The bridge states it as an equivalence for every alphabet.

### Proposition 17: the easy direction of the main theorem (a divides c)

**Statement.** If a divides c, then every c-block-respecting scan rule is a-block-respecting. Hence KL randomness in base rᵃ implies KL randomness in base rᶜ.

**Key idea.** A c-block is a union of c/a aligned a-blocks. For example, with a = 2 and c = 4, the block of positions {0,1,2,3} is {0,1} ∪ {2,3}. A gambler who reads whole c-blocks in order also reads whole a-blocks in order.

**Steps.**

1. Check the two conditions of Definition 15 for the a-block.
2. If X resists every a-block-respecting gambler, it resists the c-block-respecting ones, which are among them.
3. Apply the bridge (Theorem 16) in base rᵃ and in base rᶜ.

**Likely question.** *Why is this the right direction?* Fewer gamblers in base rᶜ means it is easier to be random there. Base rᶜ gamblers are special base rᵃ gamblers, so randomness in base rᵃ implies randomness in base rᶜ.

### Theorem 18 and Lemma 26: splitting over larger alphabets

**Statement (Theorem 18).** Split X into its *even c-blocks* (blocks number 0, 2, 4, …, each of c consecutive digits) and its *odd c-blocks* (blocks 1, 3, 5, …). If no c-block-respecting gambler succeeds on X, then at least one of the two halves is ML random.

This is the even/odd case of the splitting theorem of Merkle, Miller, Nies, Reimann and Stephan (MMNRS), which they proved for binary sequences. Kjos-Hanssen pointed out that his method needs a version over 4 or 8 letters.

**Key idea: a race to be caught.** Suppose both halves fail ML tests: T catches the even half and O catches the odd half.

- For each level 2m+2, each half is caught at some finite *witness time*: the step at which the test lists a prefix of it.
- One half, the *target* B, is caught no later than the other, the *oracle* A, at infinitely many levels m.
- The gambler reads A without betting, as an answer key. Once she has seen A caught at level 2m+2, she knows that B was caught by then too, at least for the good m.
- So she knows a finite set E, of small probability, that contains B, and she bets that B lands in E.

**Steps.**

1. **Betting on a small set.** The canonical bet on "B lands in E" is d_m(v) = r^|v| · λ(E ∩ ⟦v⟧), the probability of E given that B starts with v, scaled up.
   - It starts at λ(E), which is at most 2^(−2m−2).
   - It reaches 1 once B's prefix is inside E. That is a gain factor of 2^(2m+2).
2. **Combining all levels.** Weight level m by 2ᵐ and add up. The start is Σ 2ᵐ·2^(−2m−2) = Σ 2^(−m−2) = 1/2. Each good level contributes at least 2ᵐ, and there are infinitely many good levels, so the sum is unbounded.
3. **Truncation.** An infinite sum cannot be computed, so for the n-th target digit the gambler uses only the first κ(n) = r(n+1)+n+6 levels.
   - The neglected tail changes the bet on digit n by at most 2^(−n−6), and these errors add up to at most 1/32.
   - The starting capital is 1, while the weighted sum starts at no more than 1/2. So the capital always stays at least 15/32 above the truncated sum, in particular positive.
4. **Scheduling (Lemma 26).** This is the new part for c > 1: the gambler must read whole aligned c-blocks of X.
   - Each half is made of whole c-blocks of X, so reading one block of A or one block of B is reading one c-block of X.
   - She starts a block of B only if she has already read enough of A to compute the bets for all c digits of that block. Otherwise she reads the next block of A.
   - The needed witness times are finite, so every block of B is eventually reached.
5. **Totality.** If a requested bet would make the capital negative, which can only happen off the true sequence, she bets nothing. The scheduler is therefore a total strategy as it stands, with no need for Theorem 14.

**Likely questions.**

- *Why levels 2m+2 and weights 2ᵐ?* The weighted starting capital Σ 2ᵐ·2^(−2m−2) is finite, while the payoff at each good level is 2ᵐ, which is unbounded.
- *Is the general splitting theorem, for any computable split, also proved over larger alphabets?* No, only the even/odd case. That is enough here, and the general case is Open Question 2.

### Theorem 5: splitting stated for sequences over rᶜ letters

**Statement.** If Y over rᶜ letters is KL random, then its even-indexed digits or its odd-indexed digits form an ML random sequence.

**Proof.**

1. Write Y as a base-r sequence X with VcX = Y.
2. By the bridge (Theorem 16), no c-block-respecting gambler wins on X.
3. By Theorem 18, the even or the odd c-blocks of X form an ML random sequence.
4. Grouping the even c-blocks gives the even-indexed digits of Y, and the same holds for the odd ones. Proposition 12 transfers ML randomness between the two bases.

Taking c = 1 gives the even/odd splitting theorem over every alphabet [r].

### The r-ary Liu–Meng construction: Theorems 19 and 6

#### The binary idea (Liu and Meng)

Imagine hiding parity checks in a random binary sequence.

1. **Constraints.** Pick a finite set S of positions, called a *block*, and a system of k independent equations mod 2 on the bits in S. A typical equation reads "bit 3 + bit 17 + bit 40 is even". Choose the bits in S uniformly among all solutions, and all other bits by fair coin flips. Do this for infinitely many disjoint blocks.
2. **Too structured to be ML random.** A random sequence satisfies k independent equations with probability 2⁻ᵏ. Suppose each system can be printed by a program of length ℓ with k ≥ 2ℓ + n + 1. Consider the test that says "some program of length ℓ prints a system of rank at least 2ℓ+n+1 that the sequence satisfies". There are 2ˡ programs of length ℓ, so its probability is at most Σ_ℓ 2ˡ·2^(−2ℓ−n−1) ≤ 2⁻ⁿ. Our sequence passes this check at every level n, so it fails the test.
3. **Gamblers learn nothing until it is too late.** When a gambler reads a position in a block, either the bit is still a fair coin given what she has seen, or it is determined by what she has seen.
   - The bit is *fair* if its column is a combination of the other unread columns.
   - Otherwise it is *forced*: reading it lowers the rank of the system on the unread positions, a *rank drop*.
   - She can only profit at forced reads.
4. **Choosing the blocks.** The construction picks the blocks so that every gambler's total bet at forced reads is finite with probability 1. Her capital then stays bounded. This is the technical heart of their paper, which we reuse:
   - pools;
   - sparse candidate systems;
   - normalized strategies;
   - estimates passed from finite stages to the limit.

#### What changes over r letters

**Why not reduce to the binary case?** For odd r, such as r = 3, no yes/no question about a uniformly random digit has probability 1/2. A single ternary digit has no fair "bit".

**The fix.** Pick a prime p dividing r (the formalization takes the smallest one) and impose equations mod p on the *residues* X(k) mod p.

- **Why p must divide r:** so that the residue of a uniform digit is uniform. With r = 6 and p = 3, the residues of 0, …, 5 are 0, 1, 2, 0, 1, 2, so each residue is equally likely. With r = 3 and p = 2 they would be 0, 1, 0, which is not uniform.
- **Why p must be prime:** linear algebra needs a field, where every nonzero number can be divided by. Rank, independence and solving equations all work mod a prime.
- **The rest of the digit.** The *quotient* ⌊X(k)/p⌋ stays a uniform random number, independent of the residue. It is used nowhere by the constraints.

The paper lists six changes from the binary case, (1)–(6) in Section 6. The lemmas below are the ones with full proofs.

#### Lemma 27: each read is fair or forced, and the quotient is always uniform

**Statement.** Condition on everything the gambler has read and on all the constraints. Then:

- (a) two digits with the same residue are equally likely;
- (b) if reading position k causes no rank drop, all r digits are equally likely;
- (c) if it causes a rank drop, the residue is determined, and the r/p digits with that residue are equally likely;
- (d) positions outside all blocks are uniform.

**Proofs by symmetry.**

- **(a)** Swap two digit values with the same residue at position k. This changes nothing that any constraint, or the gambler's past, can see.
- **(b)** The column of position k is a combination of the other unread columns, so there is a vector z in the kernel of the constraint matrix with z = 1 at k and z = 0 on the read positions. Shifting all residues by t·z keeps every constraint and every digit read so far, and moves the residue at k by t. So all residues at k are equally likely, and by (a) all digits are.
- **(c)** The column is not a combination of the other unread columns. Two sequences that agree on everything read and satisfy the constraints must then have the same residue at k.
- **(d)** Nothing constrains the residue there.

**Binary example.** Take the equation x₁ + x₂ + x₃ ≡ 0 (mod 2). After reading x₁, the bit x₂ is still fair. After reading x₁ and x₂, the bit x₃ is forced.

#### Lemma 28: bounded capital if forced bets are summable

**Statement.** Suppose a gambler's total stake at forced reads is finite with probability 1. Then her capital is bounded with probability 1.

**Key idea.** Split each bet into two parts:

- the part that redistributes money *within* a residue class;
- the part that bets *on* the residue.

Accordingly, the capital factors as N = A·F, with two accounts:

- **The balanced account A.** At fair reads it holds the whole bet. At forced reads it holds only the part within each residue class, where all digits are equally likely by Lemma 27. So A is a fair game under the construction's probability law, and Ville's inequality (Lemma 23) shows that A is bounded with probability 1.
- **The forced account F.** It holds the bets on the residue at forced reads. Each factor is at most 1 + Σ|f| ≤ exp(Σ|f|), so F is at most exp(total forced stake), which is finite by assumption.

**Likely question.** *How does this compare with Liu–Meng?* They bound the capital with an L² martingale convergence argument. The klr formalization and this paper use the product factorization above, which also handles the residue classes.

#### Lemma 29: normalizing strategies (calculus appears here)

**Statement.** Every strategy can be replaced by one with the same scan rule that wins at least where the original wins and has three good properties:

- (i) each bet risks at most half the capital, and the bets average to zero;
- (ii) along any path, the sum of the squared bet fractions is at most 1/2;
- (iii) success is preserved.

**Steps.**

1. **Reserve.** Use R ≈ (d+1)/2, computed from rational approximations. It stays at least 1/4 and is unbounded where d is.
2. **Scaled returns.** Let x = (R(σe)/R(σ) − 1)/(r−1). Each return lies strictly between −1 and 1. The scaled returns still compound to unbounded growth, by Bernoulli's inequality 1 + y/(r−1) ≥ (1+y)^(1/(r−1)): scaling takes the (r−1)-th root of the growth, and the root of something unbounded is unbounded.
3. **Damping.** Bet the fraction h = x/(2(1+Q)), where Q is the sum of the squares of the past returns.
   - The damped squares telescope like the integral ∫ dQ/(1+Q)² ≤ 1: from 1+Q_{t+1} ≤ 2(1+Q_t) one gets h_t² ≤ ½·(1/(1+Q_t) − 1/(1+Q_{t+1})), so Σ h_t² ≤ 1/2.
   - This gives (ii).

**Why damping preserves success.** This is the most calculus-flavoured argument in the paper. We know C_n = ∏(1+x_t) is unbounded and stays at least some δ > 0. We want D_n = ∏(1+h_t) to be unbounded.

1. **Logarithms.** We have log(1+x) ≤ x − x²/4 for −1 < x < 1; check it by differentiating x − x²/4 − log(1+x). So the partial sums S_n = Σ x_t satisfy S_n ≥ log C_n + Q_n/4. Big returns force S_n to grow.
2. **The other direction.** We have log(1+h) ≥ h − h² for |h| ≤ 1/2, and Σh² ≤ 1/2. So log D_n ≥ Σ h_t − 1/2.
3. **Summation by parts**, the discrete version of integration by parts. With φ_t = 1/(2(1+Q_t)), which is positive and decreasing:

     Σ_{t<n} x_t φ_t = S_n φ_{n−1} + Σ_{0<t<n} S_t (φ_{t−1} − φ_t).

4. **Two cases.**
   - *Q stays bounded.* Then φ stays above a positive constant, and Σ h_t grows like a constant times S_n, which is unbounded.
   - *Q → ∞.* Then the terms Q_t(φ_{t−1} − φ_t) behave like (1/4)·dQ/(1+Q). Their sum grows like (1/4)·log(1+Q), which tends to infinity.

**Intuition.** Either the returns are small, and damping hardly changes them, or they are large. In the second case the "−x²/4" in the logarithm makes S grow at least as fast as Q/4, and dividing by 1+Q still leaves a logarithmically divergent sum, like ∫ dQ/Q.

**Likely question.** *Does the Lean proof use the same constants?* klr's formal proof uses a coefficient 1/6 where the paper uses 1/4. Both work; the paper notes this in a LaTeX comment.

#### Pools and Lemma 30: confining the constraints to one residue class

**What a pool is.** Liu–Meng choose each block inside a *pool*: a finite set of positions such that each protected gambler either reads all of them with high probability, on her "high" set Hᵢ, or misses at least a fixed fraction τ of them. Their pool lemma (Lemma 3) finds pools along positions where a weighted "probability of being read" approaches its largest limit value.

**Statement (Lemma 30).** For a-block-respecting gamblers, pools can be found inside the residue class ρ mod M, and also inside the class ρ+1. The second class needs the hypothesis that k and k+1 always lie in the same aligned a-block when k ≡ ρ.

**Steps.**

1. **Confining to class ρ.** Add two dummy gamblers that read exactly the positions k ≡ ρ (mod M), with weights 1/2 and 1/4.
   - Positions in the class get weighted read-probability at least 3/4. Positions outside get at most 1/4, because the remaining gamblers carry total weight 1/4.
   - So the pool positions eventually lie in the class.
   - The first dummy reads every in-class position on every sequence. A good pool containing an out-of-class position would be missed by it on a set of probability 1, which a good pool cannot allow.
   - Why two copies: with only the weight-1/2 copy, in-class and out-of-class positions could tie at 1/2. The second copy makes the separation strict, 3/4 against 1/4.
2. **Shifting to class ρ+1.** An a-block-respecting gambler reads k exactly when she reads k+1, because they lie in the same aligned block and she reads whole blocks. So shifting a pool by one position changes nothing for any protected gambler, and the shifted set is a good pool in class ρ+1.

#### Lemma 31: the constraints make a subsequence fail an ML test

**Statement.** Suppose infinitely many of the stage systems, namely those of stages st(0), st(1), …, involve only positions ≡ ρ (mod M) and have short descriptions. Then the subsequence of X at the positions ≡ ρ (mod M) is not ML random.

**Key idea.** Use the same "short description" test as in the binary case, applied to the subsequence.

- For a candidate subsequence Y, build the sequence that has Y's digits at the positions Mi+ρ and zeros elsewhere. Ask whether it satisfies a system printed by a short program.
- The equations only involve class-ρ positions, so the zeros do not matter. Selecting a class of positions preserves probabilities, so the measure bound p^(−k) ≤ 2^(−k) carries over.
- To keep the test listable, the program's system is accepted only after a finite check that it involves class-ρ positions only.

#### The stage construction (an outline in the paper)

At stage n the construction protects the first n+1 normalized gamblers. It then does the following.

1. **Pool.** It takes a pool of size k⁸ beyond everything used so far, where k is a trial rank.
2. **Candidates.** By a finite search it finds k²⁴ candidate pairs, each made of a support of k² pool positions and a full-rank system of k equations mod p on it. Every pool position lies in few supports, and most candidates keep full rank on any large part of the pool (Liu–Meng, Lemma 4).
3. **Choice.** It picks a candidate on which, averaged over the current law, all protected gamblers bet little at forced reads. This uses the square-summable bets from Lemma 29 and the fact that each pool position is in few supports.
4. **Completion.** It adds a horizon, saying how long to wait, encoded by bounded advice, and a right-hand side (a *syndrome*) that minimizes a computable objective.
5. **Description.** One fixed program recomputes all of this from k, the candidate's index and the advice. Its length is about half of k, which gives the description bound used in Lemma 31.

Liu–Meng's estimates (6)–(11) then show that, with probability 1, every protected gambler's forced bets are summable. The paper presents this part as a structured outline rather than a full proof. Every ingredient that changes over r letters has a full proof (Lemmas 27–31); the unchanged ones are cited to Liu–Meng; and all of it is formalized for [r].

#### Theorem 19: the construction for block-respecting gamblers

**Statement.** Let r ≥ 2, a ≥ 1 and ρ+1 < M. Suppose k and k+1 lie in the same aligned a-block whenever k ≡ ρ (mod M). Then some X:

- defeats every a-block-respecting gambler; and
- has subsequences at the positions ≡ ρ and at the positions ≡ ρ+1 (mod M) that both fail to be ML random.

**Proof.**

1. List all a-block-respecting gamblers; there are countably many. Normalize each one with Lemma 29.
2. Lemma 30 gives pools in both residue classes. Run the stage construction with even stages in class ρ and odd stages in class ρ+1.
3. For almost every sequence under the resulting law:
   - every normalized gambler's capital stays bounded, by Lemmas 27 and 28 and the summability, so neither the normalized nor the original gambler succeeds;
   - all constraints hold.
4. Fix such an X. Lemma 31, applied to the even stages and to the odd stages, shows that both subsequences fail ML tests.

#### Theorem 6: KL random but not ML random, over every alphabet

**Proof.** Run the same construction against *all* gamblers over [r], with no confinement. Lemma 31 with M = 1 and ρ = 0 says that X itself fails an ML test, while X is KL random.

**Likely question.** *Is Theorem 6 needed for the main theorem?* No. It is a by-product, the r-ary Liu–Meng theorem. The main theorem uses the confined version, Theorem 19.

### Lemma 20: the arithmetic of positions

**Statement.** If a does not divide c, then for every k ≡ c−1 (mod 2ac), positions k and k+1 lie in the same aligned a-block.

**Proof.** Write k = 2act + c − 1. Then ⌊k/a⌋ = 2ct + ⌊(c−1)/a⌋ and ⌊(k+1)/a⌋ = 2ct + ⌊c/a⌋. These are equal because a does not divide c: the a-block boundary is not between c−1 and c.

**Example.** For a = 2 and c = 3, the positions are k ≡ 2 (mod 12).

- Bits 2 and 3 lie in the same base-4 digit, the pair {2, 3}.
- In base 8, bit 2 ends digit {0, 1, 2}, which is c-block number 0 (even), and bit 3 starts digit {3, 4, 5}, which is c-block number 1 (odd).

### Theorem 21: the separation

**Statement.** If a does not divide c, some X is KL random in base rᵃ but not in base rᶜ.

**Proof.**

1. Note that a ≥ 2, since a ∤ c. Put M = 2ac and ρ = c−1. Lemma 20 is the hypothesis of Theorem 19, which gives X.
2. **Base rᵃ.** X defeats all a-block-respecting gamblers, so VₐX is KL random by the bridge.
3. **The constrained positions.**
   - A position 2act + c − 1 is the last digit of c-block number 2at, which is even. So the selection at the positions ≡ c−1 is a computable subsequence of the even half.
   - A position 2act + c is the first digit of c-block number 2at+1, which is odd. So the selection at the positions ≡ c is a computable subsequence of the odd half.
4. **Both halves fail.** Both selections fail ML tests, so by Lemma 13 both halves fail ML tests.
5. **Base rᶜ.** By Theorem 18, some c-block-respecting gambler succeeds on X. By the bridge, VcX is not KL random.

**Why the factor 2 in M = 2ac?** It puts one constrained class entirely in even c-blocks and the other entirely in odd c-blocks, so that *both* halves fail and the even/odd splitting theorem applies. With M = lcm(a, c) a class can meet blocks of both parities, and then its selection is not a subsequence of one half. For a = 3 and c = 2, the positions ≡ 1 (mod 6) are 1, 7, 13, …, which lie in c-blocks 0, 3, 6, ….

### Theorem 1, Theorem 4 and Corollary 22

- **Theorem 1.**
  - If a divides c: Proposition 17.
  - If not: Theorem 21 gives a counterexample.
- **Theorem 4.** By Theorem 3, partial and total KL randomness coincide in every base, so Theorem 1 transfers word for word.
- **Corollary 22.**
  - Apply Theorem 21 with r = 3 and (a, c) = (2, 3) to get a sequence random in base 9 but not in base 27.
  - Apply it with (a, c) = (3, 2) to get the reverse.
  - The constrained positions are k ≡ 2 (mod 12) and k ≡ 1 (mod 12) respectively. For r = 2 these are the adjacent bits that Kjos-Hanssen singled out for bases 4 and 8 in his Remark 11.8.

---

## Part IV. General questions in a talk

1. **What exactly is new?**
   - The answer to Question 11.9 for every pair of multiplicatively dependent bases. Kjos-Hanssen proved base 4 versus base 2 and outlined further cases.
   - The equivalence of partial and total strategies over every finite alphabet.
   - The even/odd splitting theorem over larger alphabets.
   - The r-ary version of the Liu–Meng construction.

   We found no earlier treatment of any of these in the literature.

2. **Why is "a divides c" the natural answer?** Reading a base-rᶜ digit means reading c base-r digits in a row. That splits evenly into base-rᵃ digits exactly when a divides c. When it does not, some base-rᶜ digit boundary cuts through the middle of a base-rᵃ digit, and the construction hides constraints right at that cut.

3. **What about bases 2 and 3?** Open. Neither kind of gambler can imitate the other, since a ternary digit is not determined by boundedly many bits. Kjos-Hanssen expects that neither base implies the other (his Remark 11.10).

4. **Why should we believe a computer proof?**
   - **The statements.** The key statements and all the definitions they use sit in short files that import only Mathlib and one another, so a human can read and check them.
   - **The checks.** Lean's kernel checks every step. `#print axioms` shows only the three standard axioms. No `sorry` (an unfinished proof) appears anywhere.
   - **The audit.** An independent audit re-checked the proofs with two other proof checkers, `leanchecker` and nanoda, and added sanity checks of the definitions. For example, random sequences exist, computable sequences are not random, and undefined strategies never win.

5. **What are the "standard axioms"?** Propositional extensionality, the axiom of choice and quotient soundness. These are the usual foundations of Lean's Mathlib library; every proof there uses them.

6. **What did the AI do?** As the paper's AI-use paragraph says, an AI system found the proofs, wrote the Lean formalization and drafted the manuscript. The formalization was checked by Lean and independently audited. The authors take full responsibility. (The authors settle the final wording.)

7. **Is there an explicit separating sequence?** No. It is shown to exist by a probabilistic argument: almost every sequence for a carefully built probability law works. For the binary Liu–Meng separation, Kjos-Hanssen shows a separating sequence can be computed from the fifth Turing jump. How complex our separating sequences must be is Open Question 3.

8. **Why do both partial and total strategies appear?** The literature uses both definitions. Theorem 3 shows they agree for every alphabet, so the main theorem holds for both (Theorem 4).

9. **Does KL randomness in base 2 imply KL randomness in base 8?** Yes: 1 divides 3. Base 2 implies every base 2ᶜ.

10. **Is base 4 versus base 16 comparable?** Base 4 implies base 16, since 2 divides 4. Base 16 does not imply base 4.

11. **Why can't one just reduce base 3 to base 2?** A ternary digit has no fair bit. The construction therefore uses residues mod a prime dividing r, which is 3 for base 3, 9 or 27.

12. **What is a "rank drop", in one sentence?** It is the moment a gambler reads a constrained digit whose value is already determined by the digits she has seen. That is the only moment she can profit, and the construction keeps those moments rare and cheap.

13. **What is Ville's inequality, in one sentence?** In a fair game starting with 1 dollar, the chance of ever reaching K dollars is at most 1/K.

14. **Why the step budget in Theorem 14?** A total strategy must answer immediately. Running the partial strategy's program for t steps and then giving up, with t growing, lets the total strategy keep moving while making sure that every answer the partial strategy eventually gives is found.

---

## Part V. A plan for a 20-minute talk

| # | Slide | Content | Time |
|---|---|---|---|
| 1 | Title and one-line result | "KL randomness in base rᵃ implies KL randomness in base rᶜ iff a divides c." | 1 min |
| 2 | Randomness as passing tests | ML randomness; base invariance (Proposition 12). | 2 min |
| 3 | Randomness as not being beaten | The casino picture; KL randomness; ML ⇒ KL; Liu–Meng 2026. | 2 min |
| 4 | Base dependence | Bits versus base-4 digits; Kjos-Hanssen's base 4 versus 2; Question 11.9. | 2 min |
| 5 | Main theorem and examples | 4/8, 9/27, rᵏ versus r; Remark 2 for dependent bases. | 2 min |
| 6 | Easy direction | The bridge and divisibility (Theorem 16, Proposition 17). | 2 min |
| 7 | Hidden constraints | The Liu–Meng idea; fair versus forced reads. | 3 min |
| 8 | Over r letters | Residues mod p; the quotient stays uniform; the capital factorization. | 2 min |
| 9 | Where to hide the constraints | Lemma 20 picture for a = 2, c = 3; M = 2ac; splitting finishes the proof. | 2 min |
| 10 | Partial versus total | Fillers, the cache and parity (Theorem 14). | 1 min |
| 11 | Formalization, AI use, open questions | Bases 2 and 3; general splits; complexity. | 1 min |
