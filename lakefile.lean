import Lake
open Lake DSL

package strategyTreeResearch

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "0df444a360eaa60ab8c11dca51a86af692955474"

@[default_target]
lean_lib Research where
  roots := #[`IndependentGeneralAudit, `MonteCarloMain, `IndependentSemanticAudit,
    `CountingBounds, `GraphClassClosure, `FiniteCounterexamples,
    `AdditionalFiniteCounterexamples]
