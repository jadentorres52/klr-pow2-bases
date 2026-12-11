import KLIndep

-- Main statements (definitions frozen in KLBase/StatementIndependent.lean)
#print axioms KLBase.Independent.independentStatement
#print axioms KLBase.Independent.independentStatementPartial
#print axioms KLBase.Independent.freeCorollaryStatement
#print axioms KLBase.Independent.freeCorollaryFourTwoStatement

-- Audit of the definitions
#print axioms KLBase.Independent.computableNotKLStatement
#print axioms KLBase.Independent.mlBaseInvariantStatement
#print axioms KLBase.Independent.mlImpliesKLStatement
#print axioms KLBase.Independent.expansionBaseViewStatement
#print axioms KLBase.Independent.partialTotalRealStatement
#print axioms KLBase.Independent.mlRealExistsStatement
#print axioms KLBase.Independent.klReal_two_iff_klRandom
#print axioms KLBase.Independent.klReal_two_iff_partialKLRandom
#print axioms KLBase.Independent.klReal_two_iff_klRandom_baseView
#print axioms KLBase.Independent.klReal_two_iff_partialKLRandom_baseView
#print axioms KLBase.Independent.klReal_two_iff_klr
#print axioms KLBase.Independent.mlReal_two_iff_klr

-- Agreement of the restated definitions with the originals
#print axioms KLIndep.indep_klRandom_iff
#print axioms KLIndep.indep_partialKLRandom_iff
#print axioms KLIndep.indep_mlRandom_iff
#print axioms KLIndep.indep_baseView_eq

-- Components
#print axioms KLIndep.kl2_kl3_incomparable
#print axioms KLIndep.Separation23.exists_real_kl2_not_kl3
#print axioms KLIndep.Separation32.exists_real_kl3_not_kl2
#print axioms KLIndep.Attack.attacker
#print axioms KLIndep.Attack32.attacker
#print axioms KLIndep.MLInvariance.mlReal_iff
#print axioms KLIndep.ComputableReals.computable_expansion
#print axioms KLIndep.free_corollary

-- Corollaries: powers of 2 against 3, powers of 3 against 2
#print axioms KLBase.Independent.exists_klReal_two_pow_not_three
#print axioms KLBase.Independent.exists_klReal_three_pow_not_two
#print axioms KLBase.Independent.exists_klReal_four_not_three
#print axioms KLBase.Independent.exists_klReal_nine_not_two

-- General theorem (KLBase/StatementIndependentGeneral.lean): q ∈ {2, 3}, q ∤ b
#print axioms KLBase.Independent.independentGeneralStatement
#print axioms KLBase.Independent.independentGeneralStatementPartial
#print axioms KLBase.Independent.independentStatement_of_general
#print axioms KLBase.Independent.exists_klReal_odd_not_two
#print axioms KLBase.Independent.exists_klReal_not_three
#print axioms KLIndep.Gen.exists_real_klb_not_klq
#print axioms KLIndep.Gen.attacker

-- Coprime bases (KLBase/StatementIndependentCoprime.lean): every coprime q, b ≥ 2
#print axioms KLBase.Independent.independentCoprimeStatement
#print axioms KLBase.Independent.independentCoprimeStatementPartial
#print axioms KLBase.Independent.incomparableCoprimeStatement
#print axioms KLBase.Independent.independentGeneralStatement_of_coprime
#print axioms KLBase.Independent.kl4_kl3_incomparable
#print axioms KLBase.Independent.kl10_kl3_incomparable
#print axioms KLIndep.Gen2.exists_real_klb_not_klq
#print axioms KLIndep.Gen2.attacker
#print axioms KLIndep.Gen2.base_of_coprime
#print axioms KLIndep.ShiftCode.law_coupledEvent_leQ
#print axioms KLGen.ConfinedStageConstruction.exists_sequenceK

-- Base b against base P b^k, P coprime to b (KLBase/StatementIndependentMixed.lean)
#print axioms KLBase.Independent.independentMixedStatement
#print axioms KLBase.Independent.independentMixedStatementPartial
#print axioms KLBase.Independent.independentRootStatement
#print axioms KLBase.Independent.exists_klReal_two_not_six
#print axioms KLBase.Independent.exists_klReal_four_not_six
#print axioms KLIndep.Gen3.exists_real_klb_not_klq
#print axioms KLIndep.Gen3.attacker
#print axioms KLIndep.Gen3.frac_bounds

-- Radical criterion (KLBase/StatementIndependentRadical.lean): a prime of q not dividing b
#print axioms KLBase.Independent.independentRadicalStatement
#print axioms KLBase.Independent.independentRadicalStatementPartial
#print axioms KLBase.Independent.inclusionRadicalStatement
#print axioms KLBase.Independent.incomparableRadicalStatement
#print axioms KLBase.Independent.independentCoprimeStatement_of_radical
#print axioms KLBase.Independent.kl6_kl10_incomparable
#print axioms KLIndep.Gen4.exists_real_klb_not_klq
#print axioms KLIndep.Gen4.attacker
#print axioms KLIndep.Gen4.dlog_exists
#print axioms KLIndep.Gen4.frac_bounds
