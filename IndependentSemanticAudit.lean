import GeneralCover
import MonteCarloGraph

/-! Read-only semantic audit of the public theorems.
This module reuses the compiled dependencies; it does not recompile their chain. -/

#check GeneralCover.exists_palette_free_cover
#check PoolMonteCarlo.Schedule
#check PoolMonteCarlo.schedule_card
#check PoolMonteCarlo.schedule_card_pos
#check PoolMonteCarlo.graph_failure_bound
#check PoolMonteCarlo.sampledGraph_triangle_free
#check PoolMonteCarlo.sampledGraph_degenerate

#print axioms GeneralCover.exists_palette_free_cover
#print axioms PoolMonteCarlo.schedule_card_pos
#print axioms PoolMonteCarlo.graph_failure_bound
#print axioms PoolMonteCarlo.sampledGraph_triangle_free
#print axioms PoolMonteCarlo.sampledGraph_degenerate
