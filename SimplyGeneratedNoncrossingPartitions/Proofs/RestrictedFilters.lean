/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.Basic

/-! # Convergence along a restricted filter on the natural numbers -/

@[expose] public section

open Filter
open scoped Topology

namespace SimplyGeneratedNoncrossingPartitions.RestrictedFilters

/-- Convergence along a cofinal restricted filter can be checked on every sequence in the
restriction that tends to infinity. -/
theorem tendsto_restricted_nat_of_sequences
    {E : Type*} [TopologicalSpace E]
    {f : ℕ → E} {x : E} {p : ℕ → Prop}
    (h : ∀ q : ℕ → ℕ, Tendsto q atTop atTop →
      (∀ k, p (q k)) → Tendsto (fun k => f (q k)) atTop (𝓝 x)) :
    Tendsto f (atTop ⊓ 𝓟 {n | p n}) (𝓝 x) := by
  rw [tendsto_iff_seq_tendsto]
  intro q hq
  rw [tendsto_inf] at hq
  have hevent : ∀ᶠ k in atTop, p (q k) := tendsto_principal.1 hq.2
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  have hqshift : Tendsto (fun k => q (k + N)) atTop atTop :=
    hq.1.comp (tendsto_add_atTop_nat N)
  have hconv := h (fun k => q (k + N)) hqshift (fun k => hN (k + N) (Nat.le_add_left N k))
  exact (tendsto_add_atTop_iff_nat (f := fun k => f (q k)) N).1 hconv

end SimplyGeneratedNoncrossingPartitions.RestrictedFilters
