module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.OpenAICrossing
public import Math.Combinatorics.DyadicFourCycles.CycleLower

@[expose] public section
namespace CycleComparison

/-- The dyadic four-cycle statement of Alpöge, an anonymous collaborator and Claude,
    derived from the OpenAI four-terminal obstruction. -/
theorem cycle_lower_bound_via_openai : ArithmeticProofFramework.DyadicCycleLowerBound :=
  lower_of_no_crossing openai_noCrossing.impossible

#print axioms cycle_lower_bound_via_openai

end CycleComparison
