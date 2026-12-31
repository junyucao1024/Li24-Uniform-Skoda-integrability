-- Adapted to Lean and Mathlib 4.37.1. Module header and imports adjusted.
-- Provenance and upstream digest in vendor-licenses/kmw.
module

public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Basis.Submodule
public import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
public import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
public import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IndexDecrease
public import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
public import Desingularization.SemistableReduction.KnudsenMumfordWaterman.PartialSumSquares
public import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IntPartialSums

@[expose] public section

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem tightSimplexBoundedSpread_of_tightSimplexPartialSumsStepOfEq (h20 : NotTightOfSmallerCombination) (hChartCoeffsOfCombination : ChartCoeffsOfCombination) (h2 : TightSimplexPartialSumsStepOfEq) : TightSimplexBoundedSpread := by
  intro n r D hD i ρ R hch S hS p hp p' hp'
  exact ⟨abs_markedCoeff_sub_le_one_of_isTight h20 hChartCoeffsOfCombination hD hch hS hp hp', h2 n r D hD i ρ R hch S hS p hp p' hp'⟩

end Desingularization.SemistableReduction.RationalConeComplexes
