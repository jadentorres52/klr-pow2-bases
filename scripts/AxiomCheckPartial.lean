import KLBase

open KLBase

-- Partial strategies: main results
#print axioms KLBase.partialKLRandom_iff_klRandom
#print axioms KLBase.partialTotalStatement
#print axioms KLBase.binaryPartialTotalStatement
#print axioms KLBase.mainStatementPartial

-- Components
#print axioms KLBase.Totalize.strategy
#print axioms KLBase.Totalize.exists_strategy_succeeds
#print axioms KLBase.Totalize.ratio_le_gain
#print axioms KLBase.Totalize.reaches
#print axioms KLBase.PartialScanRule.measure_exceeds_pow_le

-- Audit of the partial definitions
#print axioms KLBase.Strategy.toPartial_succeeds_iff
#print axioms KLBase.PartialKLRandom.klRandom
#print axioms KLBase.not_partialKLRandom_of_computable
#print axioms KLBase.MLRandom.partialKLRandom
#print axioms KLBase.exists_partialStrategy_not_total
