import KLBase

open KLBase

-- Main results
#print axioms KLBase.mainStatement
#print axioms KLBase.milestoneStatement
#print axioms KLBase.exists_separation_of_not_dvd
#print axioms KLBase.klRandom_even_or_odd

-- Components (as listed in the paper's formalization table)
#print axioms KLBase.klRandom_baseView_iff
#print axioms KLBase.BlockRespecting.of_dvd
#print axioms KLBase.klRandom_baseView_of_dvd
#print axioms KLBase.BlockRespecting.reads_iff
#print axioms KLBase.map_baseView
#print axioms KLBase.mlRandom_baseView_iff
#print axioms KLBase.Selection.not_martinLofRandom_of_comp
#print axioms KLBase.BlockScheduler.not_blockRespectingRandom_of_bets
#print axioms KLBase.BlockSplitting.blockRespectingRandom_even_or_odd
#print axioms KLBase.ResiduePools.exists_fixed_partitions_residue_pools
#print axioms KLBase.ResiduePools.goodPool_map_add
#print axioms KLBase.ResidueDescription.not_martinLofRandom_sel_of_blocks
#print axioms KLBase.ResidueConstruction.exists_blockRespectingRandom_residues_not_martinLofRandom

-- Audit
#print axioms KLBase.not_klRandom_of_computable
#print axioms KLBase.exists_mlRandom
#print axioms KLBase.MLRandom.klRandom
#print axioms KLBase.MLRandom.klRandom_of_neZero
#print axioms KLBase.klRandom_baseView_of_baseTwo
#print axioms KLBase.klRandom_baseView_one_iff
#print axioms KLBase.klRandom_baseView_two_iff
#print axioms KLBase.mlRandom_baseView_one_iff
#print axioms KLBase.baseView_two_val
