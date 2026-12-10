# A walkthrough of the proofs in "Kolmogorov–Loveland Randomness in Multiplicatively Dependent Bases"

This guide explains every proof in the paper `cie2027.tex` by Jaden Torres and Bjørn Kjos-Hanssen. It is written for a reader who knows calculus but has not studied mathematical logic or computability theory. For each result, the guide states what the result says, explains the key idea, goes through the proof step by step, and answers questions that are likely to be asked in a talk. Theorem, lemma and section numbers are those of the paper.

The guide has five parts. Part I explains the background. Part II shows how the results depend on one another. Part III goes through the proofs in the order in which they are most easily understood. Part IV collects general questions that an audience may ask. Part V proposes a plan for a twenty-minute talk.

---

## Part I. The background

### I.1. Sequences of digits and changes of base

Every real number between 0 and 1 can be written in any base b ≥ 2 as 0.d₀d₁d₂…, where each digit dᵢ is one of the numbers 0, 1, …, b − 1. The paper works mostly with the infinite list of digits rather than with the real number itself. Such an infinite list is called a *sequence*, and the paper writes it as X = X(0), X(1), X(2), …. The digits are taken from the *alphabet* [q] = {0, 1, …, q − 1}, where q is the number of possible digits. A finite list of digits is called a *word*. Words are usually denoted by σ (sigma), and σe denotes the word σ followed by the digit e.

A sequence in base r can be turned into a sequence in base rᵃ by grouping its digits. For example, every two binary digits (bits) form one base-4 digit according to the rule 00 ↦ 0, 01 ↦ 1, 10 ↦ 2 and 11 ↦ 3, and every three bits form one base-8 digit. In general, every block of a consecutive base-r digits, read with the most significant digit first, forms one base-rᵃ digit. The paper calls the grouped sequence the *base-rᵃ view* of X and writes it VₐX (Definition 7).

For instance, let X = 1 0 1 1 0 1 1 1 0 … in base 2. Then V₂X begins with the base-4 digits 2, 3, 1, 3, which come from the pairs 10, 11, 01 and 11. Similarly, V₃X begins with the base-8 digits 5, 5, 6, which come from the triples 101, 101 and 110. If X is the base-r expansion of a real number, then VₐX is the base-rᵃ expansion of the same real number.

### I.2. Probability on sequences

Imagine that each digit is produced by rolling a fair die with q faces, independently of all other digits. Under this model, the probability that a sequence begins with a given word of length n equals q⁻ⁿ. The set of all sequences that begin with a word σ is called the *cylinder* of σ and is written ⟦σ⟧. The resulting probability measure on sequences is denoted λ_q.

A set of sequences is *null*, or has *measure zero*, if its probability is 0. A statement holds for *almost every* sequence if the set of sequences for which it fails is null.

### I.3. Computable functions, c.e. sets and partial functions

A function is *computable* if some computer program, given any input, halts and outputs the correct value.

A set is *computably enumerable* (c.e.) if some program lists its elements one after another, possibly forever. For a c.e. set, one can confirm that an object belongs to the set by waiting until it appears in the list. One can never be sure, however, that an object that has not yet appeared will not appear later.

A *partial computable* function is computed by a program that may run forever on some inputs; on such inputs the function is undefined. A *total* function is one whose program halts on every input.

A real number is computable if some program, given a number n, outputs a fraction within 2⁻ⁿ of the real number. A function that assigns a real number to each word is *uniformly computable* if a single program does this for all words simultaneously.

### I.4. Martin-Löf randomness: passing every effective test

A *test* (Definition 10) is given by a program that, for each level n = 0, 1, 2, …, lists words. The sequences that begin with one of the words listed at level n form a set Uₙ, and the test is required to satisfy λ_q(Uₙ) ≤ 2⁻ⁿ for every n. A sequence *fails* the test if it belongs to every Uₙ. A sequence is *Martin-Löf random* (ML random) if it fails no test. Intuitively, a test is a property of probability zero that a program can certify step by step.

Three examples show what tests can detect.

- A computable sequence fails the test that lists, at level n, the first n digits of the sequence. When q ≥ 2, this level has probability q⁻ⁿ ≤ 2⁻ⁿ.
- A binary sequence whose even-numbered bits are all 0 fails a test.
- A sequence whose initial segments can be compressed substantially also fails a test.

There are only countably many programs, and each test is failed only by a null set of sequences. Hence almost every sequence is ML random.

### I.5. Betting strategies and Kolmogorov–Loveland randomness

The following picture explains betting strategies. The digits of a sequence are face-down cards in a row, at positions 0, 1, 2, …. A gambler starts with capital 1 and repeats three steps:

1. She chooses a card that she has not yet turned over. Her choice may depend on everything she has seen so far, and the rule by which she chooses is called the *scan rule* π.
2. She bets on the value of the chosen card.
3. She turns the card over.

The *history* σ is the list of the digits she has seen, in the order in which she saw them. On a sequence Y, her successive histories are σ₀ (the empty word), σ₁, σ₂, and so on, where σₜ₊₁ is σₜ followed by the digit of Y at position π(σₜ). This list of histories is called the *transcript*. The scan rule must be *fresh*: the gambler never chooses a card twice, because otherwise she could bet on a card whose value she already knows and win with certainty.

Her capital after history σ is written d(σ). Her bets must be *fair*. Before the next card is turned over, she distributes her capital over the q possible values of the card, and the average of the resulting capitals must equal her current capital:

  d(σ0) + d(σ1) + … + d(σ(q − 1)) = q · d(σ).

For example, in a game with a coin, betting x dollars on heads means that the capital becomes d + x if the coin shows heads and d − x if it shows tails, and the average of these two values is d. A function d with this fairness property, which also satisfies d ≥ 0 and d(empty word) = 1, is called a *capital process*; it is a special case of what probabilists call a *martingale*.

The gambler *succeeds* on a sequence if her capital along the transcript is unbounded, which means that she can become as rich as she wishes. A *strategy* (Definition 8) consists of a computable fresh scan rule and a uniformly computable capital process. A sequence is *Kolmogorov–Loveland random* (KL random) if no strategy succeeds on it. The word *nonmonotonic* means that the gambler may read the cards in any order, not only from left to right.

A *partial strategy* (Definition 9) is allowed to "hang": its program may never say which card to read next, or how to bet. A partial strategy that hangs at some history along the actual sequence fails on that sequence.

Every ML random sequence is KL random (Proposition 11), because a winning gambler can be turned into a test. Liu and Meng proved in November 2026 that the converse fails: some KL random sequence is not ML random.

### I.6. Base dependence

For ML randomness, the base in which a real number is written does not matter (Proposition 12). For KL randomness it does: Kjos-Hanssen found a real number whose base-4 expansion is KL random but whose binary expansion is not.

The reason is that a gambler in base 2 can look at the two bits of a base-4 digit separately, whereas a gambler in base 4 must learn both bits at once. A gambler with more options is stronger, and a stronger gambler makes randomness harder to achieve. Consequently, every base-4 gambler can be imitated by a base-2 gambler, so KL randomness in base 2 implies KL randomness in base 4; the converse implication fails.

Kjos-Hanssen's Question 11.9 asks whether KL randomness in a base b implies KL randomness in a base b′ exactly when b′ is a power of b.

### I.7. The results of the paper

**The main theorem.** Theorem 1 states the following. Let r ≥ 2 and a, c ≥ 1. Then the statement "for every sequence X over [r], if VₐX is KL random, then V_cX is KL random" holds if and only if a divides c. In words, KL randomness in base rᵃ implies KL randomness in base rᶜ exactly when a divides c.

The following examples illustrate the theorem.

- Since 2 divides 4, KL randomness in base 4 = 2² implies KL randomness in base 16 = 2⁴.
- Since neither of the numbers 2 and 3 divides the other, bases 4 = 2² and 8 = 2³ are incomparable: neither implies the other.
- For the same reason, bases 9 = 3² and 27 = 3³ are incomparable (Corollary 22).
- For k ≥ 2, KL randomness in base rᵏ does not imply KL randomness in base r, because k does not divide 1.

Two bases b and b′ are *multiplicatively dependent* if bᵐ = b′ⁿ for some m, n ≥ 1. Remark 2 shows that two such bases are powers of a common base r. Theorem 1 therefore answers Question 11.9 for every multiplicatively dependent pair, and the answer is "yes". For multiplicatively independent pairs, such as 2 and 3, the question remains open.

**The other results.** The paper proves four further results.

- Theorem 3 states that partial and total strategies define the same KL randomness for every alphabet size q ≥ 2. Merkle proved the binary case.
- Theorem 4 states that Theorem 1 also holds when KL randomness is defined with partial strategies.
- Theorem 5 extends the even/odd splitting theorem of Merkle, Miller, Nies, Reimann and Stephan to alphabets of size rᶜ.
- Theorem 6 states that for every alphabet size r ≥ 2, some KL random sequence is not ML random.

**What is formalized.** Every theorem, proposition and lemma of the paper is proved in Lean, a computer system that checks every step of a proof (see Part IV, question 4). Two remarks are not formalized:

- Remark 2, which concerns real numbers and multiplicatively dependent bases;
- the converse at the end of Section 3, which concerns the strategies of Merkle, Miller, Nies, Reimann and Stephan.

The outline of the stage construction in Appendix E is formalized as a combination of several Lean statements rather than as a single statement.

---

## Part II. How the results depend on one another

The following diagram shows which results each proof uses. An arrow "A ⟵ B" means that the proof of A uses B.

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
Corollary 22 (bases 9, 27)    ⟵ Theorem 21
```

The proof of the main theorem can be summarized for an audience in two sentences.

1. The implication from base rᵃ to base rᶜ when a divides c is a simulation: a gambler in base rᶜ is a special kind of gambler in base rᵃ.
2. The implication fails when a does not divide c because one can build a sequence with hidden linear constraints that gamblers in base rᵃ cannot exploit, while gamblers in base rᶜ can exploit them, since both halves of the base-rᶜ expansion fail to be ML random.

---

## Part III. The proofs

For each result, this part explains what the result says and the key idea, gives the proof step by step, and answers likely questions.

### III.1. Remark 2: multiplicatively dependent bases are powers of a common base

**What it says.** If bᵐ = b′ⁿ for some m, n ≥ 1, then there are r ≥ 2 and a, c ≥ 1 with b = rᵃ and b′ = rᶜ. Moreover, Theorem 1, which is stated for sequences, also holds for real numbers.

**Key idea.** The first part follows by comparing prime factorizations. The second part holds because the only real numbers with two base-r expansions have computable expansions, and computable expansions are never KL random.

**Proof of the first part.**

1. Let g = gcd(m, n). For each prime ℓ, write v_ℓ(b) for the exponent of ℓ in b.
2. Comparing the exponents of ℓ on both sides of bᵐ = b′ⁿ gives m·v_ℓ(b) = n·v_ℓ(b′). Dividing by g gives (m/g)·v_ℓ(b) = (n/g)·v_ℓ(b′).
3. Since m/g and n/g have no common factor, n/g divides v_ℓ(b).
4. The number r = ∏_ℓ ℓ^(g·v_ℓ(b)/n) is therefore an integer, and it satisfies b = r^(n/g) and b′ = r^(m/g).

For example, 16³ = 64² = 2¹² gives r = 4, b = 4² and b′ = 4³. One could also write 16 = 2⁴ and 64 = 2⁶ with r = 2. The answer given by Theorem 1 does not depend on this choice, because in both cases b′ is a power of b if and only if the exponent of b divides the exponent of b′.

**Proof of the second part.**

1. Every base-rᵃ expansion of a real number x is VₐX for some base-r expansion X of x.
2. If x has only one base-r expansion X, then its base-rᵃ expansion is VₐX, so KL randomness of x in base rᵃ is the same as KL randomness of VₐX.
3. If x has two base-r expansions, as binary 0.0111… = 0.1000… does, then x is an r-adic fraction, and all of its expansions in all bases rᵃ end in a constant tail.
4. Such expansions are computable, so they are not KL random in any base (Proposition 11).

Hence Theorem 1 holds for real numbers as well.

**Questions.**

1. *Is Remark 2 formalized?* No, and the paper says so. The formal theorem is about sequences, exactly as Theorem 1 is stated.
2. *Why does "b′ is a power of b" correspond to "a divides c"?* If c = ka, then rᶜ = (rᵃ)ᵏ. Conversely, if rᶜ = (rᵃ)ᵏ = r^(ak), then c = ak, because r ≥ 2.

### III.2. Proposition 11: the definitions behave as they should

**What it says.**

- Part (a): when q ≥ 2, no computable sequence is KL random, whether KL randomness is defined with total or with partial strategies.
- Part (b): ML random sequences exist, and every ML random sequence is KL random with respect to both kinds of strategies.

**Proof of (a).** If the next digit can be computed, the gambler can bet everything on it.

1. The scan rule reads the positions 0, 1, 2, … in order.
2. At each step the gambler puts her whole capital on the digit that the sequence actually has there. Her capital is therefore multiplied by q at every step and equals qᵗ after t steps.
3. This bet is fair, because the average over the q possible digits of "q·d on the correct digit and 0 on every other digit" equals d.
4. A total strategy is in particular a partial strategy, so the same strategy shows that the sequence is not KL random in the partial sense either.

**Proof of (b), existence.**

1. Each test is given by a program, and there are only countably many programs.
2. The set of sequences that fail a given test is contained in every Uₙ, so its probability is at most 2⁻ⁿ for every n. Hence its probability is 0.
3. A countable union of sets of probability 0 has probability 0.

Therefore almost every sequence is ML random, and in particular ML random sequences exist.

**Proof of (b), ML randomness implies KL randomness.** A winning gambler is turned into a test.

1. For each m, let Uₘ be the set of sequences on which the gambler's approximate capital, computed with precision 1, at some point exceeds 2ᵐ + 1.
2. A program can list Uₘ by simulating the gambler on all histories and waiting for the approximations.
3. Because the approximation is within 1 of the true capital, on every sequence in Uₘ the true capital at some point exceeds 2ᵐ. Ville's inequality (Lemma 23) bounds the probability of this event by 2⁻ᵐ.
4. If the gambler succeeds on Y, then for every m her capital along Y at some point exceeds 2ᵐ + 2. Hence Y belongs to every Uₘ and is not ML random.

Equivalently, an ML random sequence defeats every gambler.

**Question.** *Why does the paper include these sanity checks?* They show that the definitions are not vacuous: random sequences exist, and obviously non-random sequences are excluded. They therefore guard against a formal definition that is accidentally empty or trivial. The independent audit added further checks of the same kind.

### III.3. Lemma 23: Ville's inequality for scans that may hang

**What it says.** In a fair game that starts with capital 1, the probability that the capital ever exceeds 2ᵐ is at most 2⁻ᵐ. This holds even when the scan rule is partial.

**Key idea.** The lemma is the analogue of Markov's inequality, P(capital ≥ K) ≤ (expected capital)/K, for the whole course of the game rather than for a fixed time. Fairness keeps the expected capital equal to 1, and the argument stops the game at the first time the capital exceeds the threshold.

**Proof.**

1. *First passages.* Let F be the set of *first-passage* histories, that is, histories at which the capital exceeds 2ᵐ although it did not exceed 2ᵐ at any earlier history. No word in F extends another word in F, because the game is stopped at the first passage.
2. *Probability of a first passage.* The sequences on which the capital ever exceeds 2ᵐ are exactly those whose transcript passes through some word v in F. The probability of passing through a given word v equals q^(−|v|): at that point the gambler has read |v| distinct cards with prescribed values, and distinct cards are independent fair dice. If the scan program hangs before reaching v, no sequence passes through v, which only decreases the probability.
3. *The key estimate.* For every finite set of words none of which extends another, the sum of q^(−|v|)·d(v) over the set is at most 1.
   - Fairness says that q^(−|u|)·d(u) equals the sum of q^(−|ue|)·d(ue) over the digits e.
   - Hence replacing a group of sibling words ue in the set by their parent u does not decrease the sum.
   - Repeating this replacement folds the set up until only the empty word remains, or the set becomes empty. The empty word contributes d(empty word) = 1.
4. *Conclusion.* Every v in F satisfies d(v) > 2ᵐ. So the total probability Σ_{v ∈ F} q^(−|v|) is less than 2⁻ᵐ·Σ_{v ∈ F} q^(−|v|)·d(v), which is at most 2⁻ᵐ. An infinite set F is handled by applying the estimate to its finite subsets.

**Questions.**

1. *Why is a version for partial scans needed?* It gives a direct proof that ML random sequences resist partial strategies (Proposition 11(b)), without using Theorem 14.
2. *Is this a new result?* No. It is the classical inequality of Ville, stated for scan rules that may hang.

### III.4. Proposition 12: ML randomness does not depend on the base

**What it says.** For r, a ≥ 1, a sequence X over [r] is ML random if and only if its view VₐX is ML random over [rᵃ].

**Key idea.** Grouping digits is a one-to-one correspondence between sequences over [r] and sequences over [rᵃ] that preserves probabilities. A word u over [rᵃ] has probability r^(−a|u|), which is exactly the probability of the word unpack(u) over [r] obtained by writing out the digits of u in base r. Tests can therefore be translated in both directions.

**Proof that ML randomness of X implies ML randomness of VₐX.**

1. Suppose that X is ML random, and consider a test over [rᵃ].
2. Replace each listed word u by unpack(u). This gives a test over [r] whose levels have the same probabilities, and whose levels contain X exactly when the original levels contain VₐX.
3. Since X passes the translated test, VₐX passes the original test.

**Proof that ML randomness of VₐX implies ML randomness of X.**

1. Suppose that VₐX is ML random, and consider a test over [r].
2. Such a test may list words whose length is not a multiple of a. For example, with a = 2, the binary word 101 says that the first base-4 digit is 2 and that the second base-4 digit begins with the bit 1; this is not a single base-4 word. The proof therefore pads the words.
3. Let E(n, t) be the set of sequences that have a prefix of length at most t listed at level n within t steps of computation. This set is determined by the first t digits, it grows with t, and its union over all t is the n-th level of the test.
4. List a word u over [rᵃ] at level n whenever the whole cylinder of unpack(u) is contained in E(n, a·|u|). Every sequence caught at level n of the original test is caught by some such u, and the probabilities of the levels agree.
5. Since VₐX passes the new test, X passes the original test.

**Question.** *Why is KL randomness different, if ML randomness is so robust?* A test only cares about which sets of sequences are listed. A gambler also cares about the order in which information arrives and about how finely it can be split, and grouping digits changes what a gambler can do.

### III.5. Lemma 13: subsequences at computable positions

**What it says.** Let e(0) < e(1) < e(2) < … be positions given by a computable function e. If the subsequence W(e(0)), W(e(1)), … of a sequence W is not ML random, then W is not ML random.

**Key idea.** The test that catches the subsequence is pulled back to a test that catches W. The selected digits are independent fair dice, so the event "the selected subsequence lies in level n" has the same probability as level n itself.

**Proof.**

1. For a word τ, let s(τ) be the word formed by the digits of τ at those positions e(0), e(1), … that are smaller than the length of τ.
2. Let Uₙ be the set of sequences that begin with a word τ such that s(τ) is listed at level n of the test that catches the subsequence. These sets are listed by a program.
3. Uₙ has the same probability as level n of the original test.
4. W belongs to every Uₙ. If the subsequence of W begins with a word listed at level n, take τ to be a prefix of W that is long enough to contain the corresponding selected positions.

For example, "every third digit" is a computable selection. So if the sequence formed by every third digit of W fails a test, then W itself fails a test.

### III.6. Theorem 14 and Theorem 3: partial strategies are no stronger than total strategies

**What they say.** Theorem 14 states that if a partial strategy s succeeds on a sequence Y over [q], then some total strategy succeeds on Y.

Theorem 3 follows: KL randomness defined with partial strategies coincides with KL randomness defined with total strategies, for every alphabet size q ≥ 2. One direction of Theorem 3 is immediate, because every total strategy is a partial strategy with the same successes.

**The difficulty.** A partial strategy may compute forever before it says which card to read next or how much to bet, whereas a total strategy must always make a move. Two further complications arise:

- We do not know in advance whether the partial strategy will ever answer.
- Its capital is a real number that is known only through approximations, so its bets cannot be copied exactly.

**Key idea: Merkle's trick, extended to every alphabet.**

- While the simulated partial strategy is still computing, the total strategy keeps busy by reading *filler* cards of one parity, say at odd positions, without betting on them.
- If the partial strategy later asks for a card that was already read as a filler, its value is known. The total strategy feeds the value to the simulation and reads another filler instead.
- The total strategy bets only on positions of the other parity, which are never fillers. Every such position is therefore still unread when the partial strategy asks for it, and the total strategy can bet on it.

**The schedulers T₀ and T₁.** Fix b ∈ {0, 1}. The scheduler T_b keeps three pieces of information:

- a simulated history σ of the partial strategy;
- a list A of the pairs (position, digit) that it has read, which serves as a cache;
- a step budget t.

At each step, T_b runs the programs of the partial strategy for t computation steps, asking for the next position and for the approximate capitals after each possible next digit. Three cases can occur.

- **Case (W).** The programs have not finished within t steps. Then T_b reads a fresh filler of parity 1 − b, bets nothing, and increases t by one.
- **Case (F).** The programs have finished, and the requested position p has not been read. Then T_b reads p, appends the digit to σ, and resets t to 0.
  - If p has parity b, it bets on the digit, copying the partial strategy's bet from the approximations with a small safety margin.
  - If p has parity 1 − b, it bets nothing.
- **Case (C).** The programs have finished, but p was read earlier as a filler. Then T_b takes the digit of p from the cache, appends it to σ, resets t to 0, and reads a new filler without betting.

**Why the construction works.**

1. *T_b is a total strategy.* It never reads a card twice, and it never hangs, because the step budget makes every step finite. Its bets are fair and nonnegative, and its capital is a rational number. In fact its scan rule and capital are primitive recursive, which the Lean development proves.
2. *T_b follows the partial strategy along Y.* Along the true sequence, the cached digits are correct, so the simulated history is always one of the partial strategy's histories σ_k. Each history σ_{k+1} is eventually reached from σ_k, because the partial strategy is defined at σ_k: once the budget is large enough, its programs finish.
3. *T_b bets on every position of parity b that the partial strategy reads.* Every cached position is either a filler, which has parity 1 − b, or a position that the partial strategy read earlier, and the partial strategy never reads a position twice.
4. *The gains split by parity.*
   - Let w = (d + 1)/2, which corresponds to keeping half of the capital in reserve.
   - The partial strategy's gain after k steps, measured with w, is the product of the ratios w(σⱼ₊₁)/w(σⱼ) for j < k, and this product equals w(σ_k).
   - Split the product into P₀(k), the product over the steps at even positions, and P₁(k), the product over the steps at odd positions.
   - Since P₀(k)·P₁(k) = w(σ_k) is unbounded, at least one factor is unbounded: if both were at most B for all k, the product would be at most B².
   - The scheduler T_b collects the factor P_b(k), up to the errors controlled by Lemmas 24 and 25.

**Lemma 24: each copied bet is almost as good as the original.** The reserve w = (d + 1)/2 is at least 1/2, and this lower bound turns an absolute error into a relative error.

1. Let δ = 2^(−|σ|−4) be the precision of the approximations used at history σ.
2. The safe estimate ℓₑ of w(σe) satisfies w(σe) − 2δ ≤ ℓₑ ≤ w(σe).
3. The bet multiplies the capital by qℓₑ/Σℓ when the digit is e.
4. Since Σℓ ≤ Σₑ w(σe) = q·w(σ), the multiplier is at least ℓₑ/w(σ), and hence at least (w(σe) − 2δ)/w(σ).
5. Since w(σe) ≥ 1/2, we have 2δ ≤ 4δ·w(σe). Therefore the multiplier is at least (w(σe)/w(σ))·(1 − 4δ) = (w(σe)/w(σ))·(1 − 2^(−|σ|−2)).

**Lemma 25: the errors do not accumulate.**

1. The relative error at step k is a factor 1 − 2^(−k−2).
2. The product of these factors over all k is at least 1/2, because ∏(1 − x_k) ≥ 1 − Σ x_k for numbers x_k in [0, 1], and Σ_k 2^(−k−2) = 1/2.
3. The paper proves the slightly sharper bound that the capital of T_b at stage k is at least P_b(k)·(1/2 + 2^(−k−1)). The proof is by induction on k and uses the inequality (1/2 + 2x)(1 − x) ≥ 1/2 + x for 0 ≤ x ≤ 1/4. This inequality follows from expanding the left-hand side to 1/2 + (3/2)x − 2x² and using 2x² ≤ x/2.

Consequently, the capital of T_b is at least half of P_b(k), which is unbounded for the right choice of b.

**Questions.**

1. *What is new compared with Merkle's theorem?* Merkle's theorem concerns binary sequences. Here the alphabet is arbitrary, and the capital is real-valued and only approximable, which is why Lemmas 24 and 25 are needed. We found no published proof for larger alphabets.
2. *Do T₀ and T₁ depend on the sequence?* No. They are built from the programs of the partial strategy alone. Two fixed total strategies therefore together succeed wherever the partial strategy succeeds.
3. *Why do partial strategies matter?* The paper of Merkle, Miller, Nies, Reimann and Stephan defines KL randomness with partial strategies, whereas Liu and Meng and Kjos-Hanssen use total strategies. Theorem 3 makes the main theorem hold for both definitions (Theorem 4).

### III.7. Theorem 16: the bridge between base rᵃ and base r

**What it says.** For r, a ≥ 1 and a sequence X over [r], the view VₐX is KL random over [rᵃ] if and only if no strategy over [r] whose scan rule is *a-block-respecting* succeeds on X. A scan rule is a-block-respecting (Definition 15) if the following holds: whenever the gambler has read a multiple of a digits, she chooses an aligned block of positions ak, ak + 1, …, ak + a − 1, and she then reads all of it, in order, before she chooses again.

**Key idea.** Betting on a two-digit number is the same as betting first on its tens digit and then on its units digit. In the same way, a bet on one base-rᵃ digit splits into a successive bets on base-r digits, each conditional on the earlier ones.

**Proof that a successful base-rᵃ strategy gives a successful block-respecting base-r strategy.**

1. Suppose that a strategy over [rᵃ] succeeds on VₐX.
2. To read the base-rᵃ digit with index k, the simulating strategy over [r] reads the base-r positions ak, ak + 1, …, ak + a − 1 in this order. Its scan rule is therefore a-block-respecting.
3. In the middle of a block, it sets its capital to the average of the base-rᵃ capitals over all ways of completing the block.
4. These averages are fair at every base-r digit, and at block boundaries they coincide with the original capital. Hence the simulating strategy succeeds on X.

**Proof that a successful block-respecting base-r strategy gives a successful base-rᵃ strategy.**

1. Suppose that an a-block-respecting strategy over [r] succeeds on X.
2. Observe it only at block boundaries. This gives a strategy over [rᵃ], because fairness over r outcomes, applied a times in succession, yields fairness over rᵃ outcomes.
3. Within a block, the capital can grow by at most a factor r per digit, even if the gambler bets everything on one digit. So the capital inside a block is at most r^(a−1) times its value at the start of the block.
4. Unbounded capital therefore implies unbounded capital at block boundaries, and the observed strategy succeeds on VₐX.

**Question.** *Is the simulation new?* No. It is the simulation behind Kjos-Hanssen's Proposition 1.2. The bridge states it as an equivalence, for every alphabet.

### III.8. Proposition 17: the direction in which a divides c

**What it says.** If a divides c, then every c-block-respecting scan rule is a-block-respecting. Consequently, if VₐX is KL random, then V_cX is KL random.

**Key idea.** An aligned block of c positions is the union of c/a aligned blocks of a positions. For example, with a = 2 and c = 4, the block of positions {0, 1, 2, 3} is the union of {0, 1} and {2, 3}. A gambler who reads whole c-blocks in order therefore also reads whole a-blocks in order.

**Proof.**

1. One checks the two conditions of Definition 15 for a directly.
2. If X resists every a-block-respecting strategy, then it resists every c-block-respecting strategy, because these are among the a-block-respecting ones.
3. Applying the bridge (Theorem 16) for a and for c gives the conclusion.

**Question.** *Why does the implication go in this direction?* Gamblers in base rᶜ are special gamblers in base rᵃ, so there are fewer gamblers to defeat in base rᶜ, and it is easier to be random there. Hence randomness in base rᵃ implies randomness in base rᶜ.

### III.9. Theorem 18 and Lemma 26: splitting over larger alphabets

**What it says.** Split a sequence X over [r] into two halves:

- its *even c-blocks*, which are the blocks of c consecutive digits with numbers 0, 2, 4, …;
- its *odd c-blocks*, which are the blocks with numbers 1, 3, 5, ….

Theorem 18 states that if no c-block-respecting strategy succeeds on X, then the sequence of even c-blocks or the sequence of odd c-blocks is ML random. This is the even/odd case of the splitting theorem of Merkle, Miller, Nies, Reimann and Stephan, who proved it for binary sequences. Kjos-Hanssen observed (Remark 11.8) that the approach to bases 4 and 8 requires a splitting theorem over a four- or eight-letter alphabet.

**Key idea: a race to be caught.**

- Suppose, for a contradiction, that both halves fail ML tests: a test T catches the even half, and a test O catches the odd half.
- For each level 2m + 2, each half is caught at some finite *witness time*, namely the first time at which the test has listed a prefix of that half.
- One of the halves, which we call the *target* B, is caught no later than the other half, the *oracle* A, at infinitely many levels m.
- The gambler reads A without betting on it and uses it like an answer key. Once she has seen A caught at level 2m + 2, she knows the witness time of A. For each of the infinitely many good levels m, she then knows that B was caught by that time as well.
- She therefore knows a finite set E of small probability that contains B, and she bets that B lands in E.

**Proof.**

1. *Betting on a small set.* The canonical bet on the event that B lands in a set E is the capital process d_m(v) = r^|v|·λ_r(E ∩ ⟦v⟧). This is the conditional probability of E given the prefix v, scaled by r^|v|.
   - Its initial value is λ_r(E) ≤ 2^(−2m−2).
   - Its value is 1 once the prefix of B lies inside E. This is a gain by the factor 2^(2m+2).
2. *Combining all levels.* The gambler weights the bet for level m by 2ᵐ and adds the bets over all m.
   - The initial value of the sum is at most Σ_m 2ᵐ·2^(−2m−2) = Σ_m 2^(−m−2) = 1/2.
   - At every good level m, the weighted bet eventually contributes at least 2ᵐ.
   - There are infinitely many good levels, so the sum is unbounded along B.
3. *Truncation.* An infinite sum cannot be computed, so for the digit of B with index n, the gambler uses only the levels m < κ(n), where κ(n) = r(n + 1) + n + 6.
   - The neglected levels change the bet on digit n by at most 2^(−n−6), and these errors add up to at most 1/32 over all digits.
   - The gambler starts with capital 1, while the weighted sum starts at no more than 1/2. Her capital therefore always stays at least 15/32 above the truncated sum, and in particular it stays positive.
4. *Scheduling (Lemma 26).* This step is new for c > 1, because the gambler must read whole aligned c-blocks of X.
   - Each half consists of whole c-blocks of X, so reading one block of A or one block of B means reading one aligned c-block of X.
   - The gambler starts a block of B only if she has already read enough of A to compute the bets for all c digits of that block. Otherwise she reads the next block of A.
   - The witness times that she needs are finite, so every block of B is eventually reached.
5. *Totality.* If a requested bet would make the capital negative, which can only happen on sequences other than X, the gambler does not bet. The scheduler is therefore a total strategy as it stands, and Theorem 14 is not needed.

**Questions.**

1. *Why levels 2m + 2 and weights 2ᵐ?* The weighted initial capital Σ_m 2ᵐ·2^(−2m−2) is finite, while the payoff at each good level is at least 2ᵐ, and these payoffs are unbounded.
2. *Is the general splitting theorem, for an arbitrary computable split, also proved over larger alphabets?* No; only the even/odd case is proved. This case suffices here, and the general case is Open Question 2 of the paper.

### III.10. Theorem 5: splitting for sequences over rᶜ letters

**What it says.** For r, c ≥ 1, if a sequence Y over [rᶜ] is KL random, then the sequence of its even-indexed digits or the sequence of its odd-indexed digits is ML random.

**Proof.**

1. Write Y as V_cX for a sequence X over [r].
2. By the bridge (Theorem 16), no c-block-respecting strategy succeeds on X.
3. By Theorem 18, the even c-blocks or the odd c-blocks of X form an ML random sequence over [r].
4. Grouping the even c-blocks of X gives the even-indexed digits of Y, and grouping the odd c-blocks gives the odd-indexed digits.
5. Proposition 12 transfers ML randomness between base r and base rᶜ, which proves the claim.

The case c = 1 gives the even/odd splitting theorem over every alphabet [r].

### III.11. The r-ary Liu–Meng construction: Theorems 19 and 6

#### III.11.1. The binary construction of Liu and Meng

The construction hides parity checks in a random binary sequence. It has four ingredients.

1. *Constraints.* Choose a finite set S of positions, called a *block*, and a system of k independent linear equations modulo 2 on the bits at the positions in S. A typical equation states that the sum of the bits at positions 3, 17 and 40 is even. The bits in S are chosen uniformly among all solutions of the system, and all other bits are chosen by fair coin flips. This is done for infinitely many disjoint blocks.
2. *The sequence is too structured to be ML random.*
   - A random sequence satisfies k independent equations with probability 2⁻ᵏ.
   - Suppose that each system can be printed by a program of length ℓ with k ≥ 2ℓ + n + 1.
   - Consider the test whose level n consists of the sequences that satisfy, for some ℓ, a system of rank at least 2ℓ + n + 1 printed by a program of length ℓ.
   - There are 2^ℓ programs of length ℓ, so the probability of level n is at most Σ_ℓ 2^ℓ·2^(−2ℓ−n−1) ≤ 2⁻ⁿ.
   - The constructed sequence lies in every level of this test, so it fails the test.
3. *Gamblers learn nothing useful until it is too late.* When a gambler reads a position in a block, the bit there is either still a fair coin given everything she has seen, or it is determined by what she has seen.
   - The bit is *fair* if the column of the position in the system's matrix is a linear combination of the columns of the other unread positions.
   - Otherwise the bit is *forced*: reading it lowers the rank of the system restricted to the unread positions, which is called a *rank drop*.
   - A gambler can profit only at forced reads.
4. *Choosing the blocks.* The construction chooses the blocks so that, with probability 1, every gambler's total stake at forced reads is finite, which keeps her capital bounded. This is the technical core of Liu and Meng's paper, and the present paper reuses it. Its components are pools of positions, sparse candidate systems, normalized strategies, and estimates that are transferred from finite stages to the limit.

#### III.11.2. What changes over r letters

**Why a reduction to the binary case fails.** For odd r, such as r = 3, no yes/no question about a uniformly random digit has probability exactly 1/2, so a single ternary digit contains no fair bit. The paper therefore fixes a prime p that divides r (the formalization takes the smallest one), and it imposes linear equations modulo p on the *residues* X(k) mod p of the digits.

**Why p must divide r.** The prime must divide r so that the residue of a uniformly random digit is uniformly distributed.

- With r = 6 and p = 3, the residues of the digits 0, 1, …, 5 are 0, 1, 2, 0, 1, 2, so each residue occurs equally often.
- With r = 3 and p = 2, the residues would be 0, 1, 0, which is not uniform.

**Why p must be prime.** Linear algebra requires a field, in which every nonzero element can be inverted. Rank, linear independence and the solution of linear systems all behave as usual modulo a prime.

**The rest of the digit.** The remaining part of each digit, its *quotient* ⌊X(k)/p⌋, is uniformly distributed and independent of the residue, and the constraints do not involve it.

Section 6 of the paper lists six changes from the binary case, numbered (1) to (6). The following lemmas are the ones that receive full proofs in Appendix E.

#### III.11.3. Lemma 27: each read is fair or forced, and the quotient stays uniform

**What it says.** Condition on everything the gambler has read and on all constraints. Then the following hold at the next position k that she reads.

- (a) Two digits with the same residue are equally likely.
- (b) If reading k causes no rank drop in the block containing k, all r digits are equally likely.
- (c) If reading k causes a rank drop, the residue at k is determined, and the r/p digits with that residue are equally likely.
- (d) If k lies outside all blocks, all digits are equally likely.

**Proof.** All four parts are proved by symmetry arguments.

- *(a)* Exchanging two digit values with the same residue at position k preserves the probability measure, every constraint, and everything the gambler has seen.
- *(b)* The column of position k is a linear combination of the other unread columns. Hence there is a vector z in the kernel of the constraint matrix with z = 1 at k and z = 0 at every position already read. Adding t·z to the residues, for any t, preserves every constraint and every digit read so far, and it adds t to the residue at k. Hence all residues at k are equally likely, and by (a) all digits are.
- *(c)* The column of k is not a combination of the other unread columns. It follows that two sequences that agree on everything read and satisfy the constraints have the same residue at k.
- *(d)* Nothing constrains the digit at k.

A binary example illustrates (b) and (c). For the equation x₁ + x₂ + x₃ ≡ 0 (mod 2), the bit x₂ is still fair after x₁ has been read. After x₁ and x₂ have been read, however, the bit x₃ is forced.

#### III.11.4. Lemma 28: the capital is bounded when the forced stakes are summable

**What it says.** Suppose that, with probability 1, the sum over the forced reads of the gambler's total stakes is finite. Then, with probability 1, her capital is bounded.

**Key idea and proof.** Each bet is split into two parts: the part that redistributes money *within* a residue class, and the part that bets *on* the residue. Correspondingly, the capital factors as N = A·F.

1. *The balanced account A.* A fair read contributes its whole bet to A, and a forced read contributes only the redistribution within each residue class, where all digits are equally likely by Lemma 27. Therefore A is a fair game under the probability law of the construction. The argument of Ville's inequality (Lemma 23), applied with the probabilities of that law, shows that A is bounded with probability 1.
2. *The forced account F.* F records the bets on the residue at forced reads. Each of its factors is at most 1 + Σ|f| ≤ exp(Σ|f|), where Σ|f| is the total stake at that read. Hence F is at most the exponential of the total forced stake, which is finite by assumption.

**Question.** *How does this compare with Liu and Meng's proof?* They bound the capital with an L² martingale convergence argument. The klr formalization and this paper use the product factorization instead, which also handles the residue classes.

#### III.11.5. Lemma 29: normalization of strategies

**What it says.** Every strategy over [r] can be replaced by a strategy with the same scan rule and positive rational capital that has three properties.

- (i) At every step, each bet risks at most half of the capital, and the bet fractions sum to zero over the r digits.
- (ii) Along every path, the sum of the squares of the realized bet fractions is at most 1/2.
- (iii) The new strategy succeeds on every sequence on which the original strategy succeeds.

**Proof.** The normalization has three steps.

1. *Reserve.* The capital R is a rational approximation of (d + 1)/2, computed from the approximations of d. It satisfies R ≥ 1/4, and it is unbounded wherever d is unbounded.
2. *Scaled returns.* Let x = (R(σe)/R(σ) − 1)/(r − 1). Every such return lies strictly between −1 and 1, and the returns sum to zero over the digits e. The scaled returns still compound to unbounded growth wherever R is unbounded. This follows from Bernoulli's inequality, 1 + y/(r − 1) ≥ (1 + y)^(1/(r−1)) for y ≥ −1: scaling the returns keeps at least the (r − 1)-th root of the growth, and a root of an unbounded quantity is unbounded.
3. *Damping.* The new strategy bets the fraction h = x/(2(1 + Q)), where Q is the sum of the squares of the earlier realized returns.
   - Because each return is less than 1 in absolute value, 1 + Q_{t+1} ≤ 2(1 + Q_t).
   - Therefore h_t² ≤ (1/2)·(1/(1 + Q_t) − 1/(1 + Q_{t+1})).
   - Summing this telescoping bound gives Σ_t h_t² ≤ 1/2, which is property (ii). The computation resembles the integral ∫ dQ/(1 + Q)² ≤ 1.

**Why damping preserves success.** This is the argument of the paper that relies most on calculus. Let C_n = ∏_{t<n}(1 + x_t). This product is unbounded and stays at least some δ > 0, and δ ≤ 1 because C₀ = 1. The goal is to show that D_n = ∏_{t<n}(1 + h_t) is unbounded.

1. *An upper bound for the logarithm.* For −1 < x < 1, log(1 + x) ≤ x − x²/4; this can be checked by differentiating x − x²/4 − log(1 + x). Hence the partial sums S_n = Σ_{t<n} x_t satisfy S_n ≥ log C_n + Q_n/4. Large returns therefore force S_n to grow.
2. *A lower bound for the logarithm.* For |h| ≤ 1/2, log(1 + h) ≥ h − h². Since Σ h_t² ≤ 1/2, this gives log D_n ≥ Σ_{t<n} h_t − 1/2.
3. *Summation by parts.* This is the discrete analogue of integration by parts. With φ_t = 1/(2(1 + Q_t)), which is positive and nonincreasing,

     Σ_{t<n} x_t φ_t = S_n φ_{n−1} + Σ_{0<t<n} S_t(φ_{t−1} − φ_t).

   Since S_t ≥ log δ + Q_t/4 and φ_{t−1} − φ_t ≥ 0, the last sum is at least (1/2)·log δ + (1/4)·Σ_{0<t<n} Q_t(φ_{t−1} − φ_t).
4. *Two cases.*
   - If Q stays bounded, then φ stays above a positive constant, and Σ h_t grows at least like a positive constant times S_n, which is unbounded.
   - If Q tends to infinity, the boundary term S_nφ_{n−1} is at least (1/2)·log δ. Moreover, once Q_t ≥ 1, the terms Q_t(φ_{t−1} − φ_t) are at least (1/4)·(Q_t − Q_{t−1})/(1 + Q_{t−1}). Their sum therefore grows at least like (1/4)·log(1 + Q_t), which tends to infinity, just as ∫ dQ/(1 + Q) = log(1 + Q) does. Hence Σ h_t, and with it log D_n, tends to infinity.

The intuition is the following. Either the returns are small, in which case damping hardly changes them, or they are large. In the second case, the term −x²/4 in the logarithm makes S grow at least as fast as Q/4, and dividing by 1 + Q still leaves a sum that diverges logarithmically.

**Question.** *Does the Lean proof use the same constants?* The formal proof in klr uses a coefficient 1/6 where the paper uses 1/4. Both choices work, and the paper records the difference in a LaTeX comment.

#### III.11.6. Lemma 30: pools confined to one residue class

**What a pool is.** Liu and Meng choose each block inside a *pool*. A pool is a finite set of positions with the following property for each protected gambler. On a set H_i of sequences, she reads all positions of the pool, except on a set of small probability. Outside H_i, she misses at least a fixed fraction τ of the positions, again except on a set of small probability. Liu and Meng's pool lemma (their Lemma 3) finds pools along positions at which a weighted probability of being read approaches its largest limit value.

**What it says.** Let M and ρ satisfy ρ + 1 < M, and suppose that positions k and k + 1 lie in the same aligned a-block whenever k ≡ ρ (mod M). Then, for a-block-respecting gamblers, good pools can be found inside the residue class of ρ modulo M, and also inside the class of ρ + 1.

**Proof.** The proof has two steps.

1. *Confinement to the class of ρ.* Two auxiliary gamblers are added that read exactly the positions k ≡ ρ (mod M), with weights 1/2 and 1/4 in the weighted read probability.
   - Every position in the class then has weighted read probability at least 3/4. Every position outside the class has weighted read probability at most 1/4, because the remaining gamblers carry total weight 1/4.
   - Hence the positions along which the pools are selected eventually lie in the class.
   - Moreover, the first auxiliary gambler reads every position of the class on every sequence. A good pool that contained a position outside the class would therefore be missed by this gambler on a set of probability 1, which a good pool cannot allow.
   - Two copies are used for the following reason. With only the copy of weight 1/2, positions inside and outside the class could both have weighted read probability 1/2. The second copy makes the separation strict: 3/4 against 1/4.
2. *Shifting to the class of ρ + 1.* An a-block-respecting gambler reads position k exactly when she reads position k + 1, because the two positions lie in the same aligned block and she reads whole blocks. Shifting a pool by one position therefore changes nothing for any protected gambler, and the shifted set is a good pool in the class of ρ + 1.

#### III.11.7. Lemma 31: the constraints make a subsequence fail an ML test

**What it says.** Let (B_j) be blocks with constraints, and make three assumptions.

- Every B_j has a description: a binary program of length |q_j| that prints its system, where 2|q_j| + j + 1 is at most the rank of the system.
- The function st satisfies st(n) ≥ n for every n, and every block B_{st(n)} involves only positions congruent to ρ modulo M.
- The sequence X satisfies all the constraints.

Then the subsequence of X at the positions congruent to ρ modulo M is not ML random.

**Proof.** The test is the short-description test of the binary case, applied to the subsequence.

1. For a candidate subsequence Y, build the sequence that has the digits of Y at the positions Mi + ρ and zeros elsewhere. Ask whether this sequence satisfies a system of sufficiently large rank that is printed by a short program.
2. Because the equations involve only positions in the class of ρ, the zeros at the other positions do not matter.
3. Selecting the positions of one class preserves probabilities. So the measure bound p^(−k) ≤ 2^(−k) for a system of rank k carries over to the subsequence, and the same counting over programs as in the binary case bounds the probability of level n by 2⁻ⁿ.
4. To keep the test listable, a printed system is accepted only after a finite check that it involves only positions of the class of ρ.
5. For each n, the block B_{st(n)} witnesses that the subsequence of X lies in level n.

#### III.11.8. The stage construction, which the paper presents as an outline

At stage n, the construction protects the first n + 1 normalized gamblers and proceeds as follows.

1. It takes a pool of size k⁸ beyond all positions used so far, where k is a trial rank.
2. By a finite search, it finds k²⁴ candidate pairs. Each consists of a support of k² positions of the pool and a system of k independent equations modulo p on that support. The list is chosen so that every pool position lies in few supports, and so that most candidates keep full rank on every large part of the pool (Liu and Meng, Lemma 4).
3. It chooses a candidate on which, averaged over the current probability law, all protected gamblers stake little at forced reads. This choice uses the square-summable bets of Lemma 29 and the fact that each pool position lies in few supports.
4. It adds a horizon, which says how long to wait and is encoded by bounded advice. It also adds a right-hand side for the equations, called a *syndrome*, which minimizes a computable objective.
5. One fixed program recomputes all of these choices from k, the index of the chosen candidate, and the advice. Its length is about half of k, which gives the description bound used in Lemma 31.

Liu and Meng's estimates (6) to (11) then show that, with probability 1, the forced stakes of every protected gambler are summable.

The paper presents this part as a structured outline rather than a full proof. Every ingredient that changes over r letters has a full proof (Lemmas 27 to 31). The unchanged ingredients are cited to Liu and Meng, and all of them are formalized for the alphabet [r].

#### III.11.9. Theorem 19: the construction for block-respecting gamblers

**What it says.** Let r ≥ 2, a ≥ 1 and ρ + 1 < M, and suppose that positions k and k + 1 lie in the same aligned a-block whenever k ≡ ρ (mod M). Then there is a sequence X over [r] with two properties:

- no a-block-respecting strategy succeeds on X;
- neither the subsequence of X at the positions congruent to ρ modulo M nor the subsequence at the positions congruent to ρ + 1 modulo M is ML random.

**Proof.**

1. List all strategies over [r] whose scan rules are a-block-respecting. There are countably many, because each is given by programs.
2. Normalize each of them with Lemma 29. The normalized strategies have the same scan rules.
3. Lemma 30 provides pools in both residue classes. So the stage construction can be run with the even stages in the class of ρ and the odd stages in the class of ρ + 1.
4. Under the resulting probability law, almost every sequence has two properties.
   - By Lemmas 27 and 28 and the summability of the forced stakes, the capital of every normalized strategy is bounded along the sequence. So no normalized strategy succeeds, and by Lemma 29(iii) no original strategy succeeds.
   - The sequence satisfies all constraints.
5. Fix such a sequence X. Lemma 31, applied with st(n) = 2n to the class of ρ and with st(n) = 2n + 1 to the class of ρ + 1, shows that neither subsequence is ML random.

#### III.11.10. Theorem 6: a KL random sequence that is not ML random, over every alphabet

**Proof.**

1. The same construction is run against all strategies over [r], without confinement, using the pools of Liu and Meng's Lemma 3.
2. Almost every sequence under the resulting law is KL random and satisfies all constraints.
3. Lemma 31 with M = 1, ρ = 0 and st(n) = n shows that such a sequence is not ML random.

**Question.** *Is Theorem 6 needed for the main theorem?* No. It is a by-product, the r-ary form of the Liu–Meng theorem. The main theorem uses the confined version, Theorem 19.

### III.12. Lemma 20: the arithmetic of positions

**What it says.** If a does not divide c, then for every position k ≡ c − 1 (mod 2ac), the positions k and k + 1 lie in the same aligned a-block, that is, ⌊k/a⌋ = ⌊(k + 1)/a⌋.

**Proof.**

1. Write k = 2act + c − 1.
2. Then ⌊k/a⌋ = 2ct + ⌊(c − 1)/a⌋ and ⌊(k + 1)/a⌋ = 2ct + ⌊c/a⌋.
3. These two numbers are equal because a does not divide c, so no a-block boundary lies between c − 1 and c.

**Example.** For a = 2 and c = 3, the relevant positions are k ≡ 2 (mod 12).

- Bits 2 and 3 lie in the same base-4 digit, namely the one formed by bits 2 and 3.
- In base 8, however, bit 2 is the last bit of the digit formed by bits 0, 1 and 2, which is c-block number 0, an even block.
- Bit 3 is the first bit of the digit formed by bits 3, 4 and 5, which is c-block number 1, an odd block.

### III.13. Theorem 21: the separation

**What it says.** Let r ≥ 2 and a, c ≥ 1, and suppose that a does not divide c. Then there is a sequence X over [r] such that VₐX is KL random and V_cX is not KL random.

**Proof.**

1. Since a does not divide c, a ≥ 2. Put M = 2ac and ρ = c − 1; then ρ + 1 = c < M.
2. Lemma 20 is the hypothesis of Theorem 19, which provides a sequence X.
3. No a-block-respecting strategy succeeds on X, so VₐX is KL random by the bridge (Theorem 16).
4. A position 2act + c − 1 is the last digit of the c-block with number 2at, which is even. So the subsequence of X at the positions congruent to c − 1 modulo M is a computable subsequence of the even half of X.
5. A position 2act + c is the first digit of the c-block with number 2at + 1, which is odd. So the subsequence at the positions congruent to c is a computable subsequence of the odd half.
6. By Theorem 19, neither subsequence is ML random, so by Lemma 13 neither half is ML random.
7. By Theorem 18, some c-block-respecting strategy succeeds on X, and by the bridge, V_cX is not KL random.

**Why the factor 2 in M = 2ac?** The factor 2 places one constrained class entirely in even c-blocks and the other entirely in odd c-blocks. Both halves then fail to be ML random, and the even/odd splitting theorem applies. With M = lcm(a, c), a residue class can meet c-blocks of both parities, and then its subsequence is not a subsequence of one half. For example, for a = 3 and c = 2, the positions congruent to 1 modulo 6 are 1, 7, 13, …, and they lie in the c-blocks with numbers 0, 3, 6, ….

### III.14. Theorem 1, Theorem 4 and Corollary 22

**Theorem 1.** If a divides c, the implication holds by Proposition 17. If a does not divide c, Theorem 21 provides a sequence for which the implication fails.

**Theorem 4.** By Theorem 3, KL randomness defined with partial strategies coincides with KL randomness defined with total strategies in every base. Theorem 1 therefore holds unchanged for partial strategies.

**Corollary 22.**

- Applying Theorem 21 with r = 3 and (a, c) = (2, 3) gives a sequence whose base-9 view is KL random and whose base-27 view is not.
- Applying it with (a, c) = (3, 2) gives a sequence with the opposite behaviour.
- The constrained positions are those congruent to 2 modulo 12 in the first case and those congruent to 1 modulo 12 in the second.

For r = 2, these are the pairs of adjacent bits that Kjos-Hanssen singled out for bases 4 and 8 in his Remark 11.8.

---

## Part IV. General questions in a talk

1. **What exactly is new?** The paper contributes four results:
   - the answer to Question 11.9 for every pair of multiplicatively dependent bases (Kjos-Hanssen proved the case of bases 4 and 2 and outlined further cases);
   - the equivalence of partial and total strategies over every finite alphabet;
   - the even/odd splitting theorem over larger alphabets;
   - the r-ary version of the Liu–Meng construction.

   We found no earlier treatment of any of these four results in the literature.

2. **Why is "a divides c" the natural condition?** Reading one base-rᶜ digit means reading c consecutive base-r digits. These aligned blocks of c digits are unions of aligned blocks of a digits exactly when a divides c. When a does not divide c, some boundary between base-rᶜ digits falls inside a base-rᵃ digit, and the construction places its constraints at exactly such a boundary.

3. **What about bases 2 and 3?** This case is open. Neither kind of gambler can imitate the other, because a ternary digit is not determined by any bounded number of bits. Kjos-Hanssen expects that neither base implies the other (his Remark 11.10).

4. **Why should we believe a computer-checked proof?** There are three reasons.
   - The main statements and all the definitions they use are contained in short files that import only Mathlib and one another. A human reader can therefore check that they say what the paper says.
   - Lean's kernel checks every step of every proof. For the main theorems and their components, the command `#print axioms` reports only the three standard axioms, and no `sorry` (the marker of an unfinished proof) occurs in the development.
   - An independent audit re-checked the proofs with two other proof checkers, `leanchecker` and nanoda. It also added sanity checks of the definitions: for example, that random sequences exist, that computable sequences are not random, and that undefined strategies never succeed. The authors should confirm this description of the audit; see the checklist.

5. **What are the standard axioms?** They are propositional extensionality, the axiom of choice, and the soundness of quotients. Lean's mathematical library Mathlib is built on these three axioms and adds no others.

6. **What did the AI system do?** As the paper's paragraph on the use of generative AI states, an AI system found the proofs, wrote the Lean formalization and drafted the manuscript. The formalization was checked by Lean and independently audited, and the authors take full responsibility for the paper. The authors will settle the final wording of this paragraph.

7. **Is there an explicit separating sequence?** No. Its existence is proved by a probabilistic argument: almost every sequence under a carefully constructed probability law has the required properties. For the binary Liu–Meng separation, Kjos-Hanssen shows that a separating sequence can be computed from the fifth Turing jump of the empty set. How complex the separating sequences of this paper must be is Open Question 3.

8. **Why do both partial and total strategies appear?** The literature uses both definitions. Theorem 3 shows that they agree for every alphabet, so the main theorem holds for both (Theorem 4).

9. **Does KL randomness in base 2 imply KL randomness in base 8?** Yes, because 1 divides 3. In general, KL randomness in base 2 implies KL randomness in every base 2ᶜ.

10. **Are bases 4 and 16 comparable?** KL randomness in base 4 implies KL randomness in base 16, because 2 divides 4. The converse fails, because 4 does not divide 2.

11. **Why can one not simply reduce base 3 to base 2?** A ternary digit contains no fair bit. The construction therefore uses residues modulo a prime that divides r, which is 3 for the bases 3, 9 and 27.

12. **What is a rank drop?** A rank drop occurs when a gambler reads a constrained digit whose residue is already determined by the digits she has seen. It is the only moment at which she can profit, and the construction keeps such moments rare and cheap.

13. **What is Ville's inequality?** In a fair game that starts with one dollar, the probability of ever reaching K dollars is at most 1/K.

14. **Why does Theorem 14 use a step budget?** A total strategy must make a move at every step. The total strategy runs the partial strategy's programs for t steps and then gives up, with t increasing. This lets it keep moving while guaranteeing that it finds every answer that the partial strategy eventually gives.

---

## Part V. A plan for a twenty-minute talk

The following plan allots the twenty minutes to eleven slides.

1. **Title and result (1 minute).** State the main theorem in one sentence: KL randomness in base rᵃ implies KL randomness in base rᶜ if and only if a divides c.
2. **Randomness as passing tests (2 minutes).** Define ML randomness and state its base invariance (Proposition 12).
3. **Randomness as resisting gamblers (2 minutes).**
   - Present the casino picture and define KL randomness.
   - State that ML randomness implies KL randomness.
   - State the Liu–Meng separation of 2026.
4. **Base dependence (2 minutes).**
   - Compare bits with base-4 digits.
   - State Kjos-Hanssen's result on bases 4 and 2.
   - State Question 11.9.
5. **The main theorem and examples (2 minutes).** Discuss the pairs 4 and 8, 9 and 27, and rᵏ and r. Explain with Remark 2 why the theorem covers all multiplicatively dependent pairs.
6. **The easy direction (2 minutes).** Explain the bridge and the divisibility argument (Theorem 16 and Proposition 17).
7. **Hidden constraints (3 minutes).** Explain the idea of Liu and Meng and the difference between fair and forced reads.
8. **The construction over r letters (2 minutes).**
   - Explain residues modulo p.
   - Explain why the quotient stays uniform.
   - Explain the factorization of the capital.
9. **Where the constraints are hidden (2 minutes).**
   - Draw the picture of Lemma 20 for a = 2 and c = 3.
   - Explain the modulus M = 2ac.
   - Show how the splitting theorem completes the proof.
10. **Partial versus total strategies (1 minute).** Explain fillers, the cache and the role of parity (Theorem 14).
11. **Formalization, AI use and open questions (1 minute).**
    - Mention the Lean development and its checks.
    - Mention the use of AI.
    - State the open questions on bases 2 and 3, on general splits, and on complexity.
