/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.Computability.SingleOracle.Evaln

/-!
# Evaluation of oracle programs through finite tables of answers

This file adds to `TauCeti.Computability.SingleOracle.Evaln` a description of the values of a
program relative to a partial oracle by its bounded runs against finite tables of answers. For a
total oracle, `TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln_range_map` does this with the
initial segments of the oracle. A partial oracle has no such segments, and the table has an optional
answer at each address.

## Main statements

* `TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln_getD`: the values of a program relative to a
  partial oracle are exactly the outputs of its successful runs against the finite tables of
  optional answers in which every answer is a value of the oracle.
-/

public section

namespace TauCeti.Oracle.Single.Code

/-- **Evaluation through finite tables.** The values of a program relative to a partial oracle `O`
are exactly the outputs of its successful runs, at some fuel `k`, against the finite tables `l` of
optional answers in which every answer is a value of `O`. No answer is supplied beyond the length of
`l`. -/
theorem mem_eval_iff_exists_evaln_getD {O : ℕ →. ℕ} {c : Code} {n y : ℕ} :
    y ∈ eval O c n ↔ ∃ (l : List (Option ℕ)) (k : ℕ),
      (∀ z w, l.getD z none = some w → w ∈ O z) ∧
        ∃ d, evaln (fun z ↦ l.getD z none) k c n = some d ∧ d.output = y := by
  classical
  constructor
  · intro h
    obtain ⟨k, d, hd, hdy⟩ := exists_evaln_eq_some_of_mem_eval
      (σ := fun z ↦ (O z).toOption) (fun z y ↦ Part.mem_toOption.2) h
    -- the table of the answers below the fuel, which are the only ones that the run can read
    have hget {z : ℕ} (hz : z < k) :
        ((List.range k).map fun z ↦ (O z).toOption).getD z none = (O z).toOption := by
      simp [List.getD_eq_getElem?_getD, hz]
    refine ⟨(List.range k).map fun z ↦ (O z).toOption, k, fun z w hw ↦ ?_, d,
      evaln_eq_some_of_eqOn hd fun z hz ↦ ?_, hdy⟩
    · have hk : z < k := by
        by_contra hk
        simp [List.getD_eq_getElem?_getD, hk] at hw
      rw [hget hk] at hw
      exact Part.mem_toOption.1 hw
    · exact (hget ((Set.mem_Iio.1 hz).trans_le (evaln_use_le hd))).symm
  · rintro ⟨l, k, hl, d, hd, rfl⟩
    exact evaln_sound hd fun z _ y hy ↦ hl z y hy

end TauCeti.Oracle.Single.Code
