module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02543.FlowTheoryCore
public import Papers.arxiv_2403_02543.FlowTheoryRobust

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aaronson's Flow Hidden-Variable Theory (`T_flow`): Bounded KKT Optimality Certificates

This module re-exports `FlowTheoryCore` and `FlowTheoryRobust` and constructs bounded-norm KKT
primal-dual optimality certificates (`|α|, |β| ≤ 2 d`, `0 ≤ γ ≤ 4 d + 1`) for `flowJoint ρ U` via
`2 d`-step Bellman–Ford shortest-path potentials on the residual graph, together with quantitative
certificate soundness used in `DQMA ⊆ NEXP`.

## Main results

* `Papers.arxiv_2403_02543.exists_bounded_kkt_dual`: bounded-norm KKT dual multipliers for
  `flowJoint ρ U`.
* `Papers.arxiv_2403_02543.flowJoint_norm_sq_sub_le_of_kkt`: quantitative primal-dual certificate
  soundness.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Matrix Finset Real
open scoped RealInnerProductSpace BigOperators

/-! ### Part 5: Bounded-Norm KKT Dual Optimality Certificates for `flowJoint` -/

/-- Existence of bounded-norm exact KKT dual multipliers `(α, β, γ)` (`|α|, |β| ≤ 2 d`,
`0 ≤ γ ≤ 4 d + 1`) certifying `flowJoint ρ U = metricProjection (flowPolytope ρ U) 0`, constructed
explicitly via `2 d`-step Bellman–Ford shortest-path potentials on the residual graph. -/
theorem exists_bounded_kkt_dual {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    (U : unitaryGroup (Fin d) ℂ) :
    let P := flowJoint ρ U
    let p : Fin d → ℝ := fun i => (ρ i i).re
    let q : Fin d → ℝ := fun j =>
      (((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re
    let c : Fin d → Fin d → ℝ := fun i j => 3 * ‖(U : Matrix (Fin d) (Fin d) ℂ) j i‖
    ∃ (α β : Fin d → ℝ) (γ : Fin d → Fin d → ℝ),
      (∀ i, -(2 * d : ℝ) ≤ α i ∧ α i ≤ 0) ∧
      (∀ j, 0 ≤ β j ∧ β j ≤ 2 * d) ∧
      (∀ i j, 0 ≤ γ i j ∧ γ i j ≤ 4 * d + 1) ∧
      (∀ i j, 0 ≤ P.ofLp (i, j) + α i + β j + γ i j) ∧
      (∑ i : Fin d, ∑ j : Fin d, P.ofLp (i, j) ^ 2) +
        (∑ i : Fin d, α i * p i) + (∑ j : Fin d, β j * q j) +
        (∑ i : Fin d, ∑ j : Fin d, γ i j * c i j) = 0 := by
  classical
  dsimp only
  set P := flowJoint ρ U
  let p : Fin d → ℝ := fun i => (ρ i i).re
  let q : Fin d → ℝ := fun j =>
    (((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re
  let c : Fin d → Fin d → ℝ := fun i j => 3 * ‖(U : Matrix (Fin d) (Fin d) ℂ) j i‖
  have hP_mem := flowJoint_mem hρ U
  have hP_le1 (i j : Fin d) : P.ofLp (i, j) ≤ 1 := by
    have h1 := (hP_mem.1 i j).1
    have h2 : P.ofLp (i, j) ≤ ∑ j' : Fin d, P.ofLp (i, j') :=
      Finset.single_le_sum (fun j' _ => (hP_mem.1 i j').1) (Finset.mem_univ j)
    rw [hP_mem.2.1 i] at h2
    have h3 : p i ≤ ∑ i' : Fin d, p i' :=
      Finset.single_le_sum (fun i' _ => density_diag_nonneg hρ i') (Finset.mem_univ i)
    rw [density_sum_diag hρ] at h3
    exact h2.trans h3
  -- Residual graph on V = Fin d ⊕ Fin d with edge predicate E and cost w
  let V := Fin d ⊕ Fin d
  let E : V → V → Prop := fun u v =>
    match u, v with
    | .inl i, .inr j => P.ofLp (i, j) < c i j
    | .inr j, .inl i => 0 < P.ofLp (i, j)
    | _, _ => False
  let w : V → V → ℝ := fun u v =>
    match u, v with
    | .inl i, .inr j => P.ofLp (i, j)
    | .inr j, .inl i => -P.ofLp (i, j)
    | _, _ => 0
  have hw_bnd (u v : V) : -1 ≤ w u v ∧ w u v ≤ 1 := by
    rcases u with i | j <;> rcases v with i' | j' <;> dsimp only [w]
    · constructor <;> norm_num
    · exact ⟨by linarith [(hP_mem.1 i j').1], hP_le1 i j'⟩
    · exact ⟨by linarith [hP_le1 i' j], by linarith [(hP_mem.1 i' j).1]⟩
    · constructor <;> norm_num
  -- No negative-cost directed cycle in (E, w)
  have hno_neg_cycle : ∀ (m : ℕ) (cy : Fin (m + 1) → V),
      0 < m → cy 0 = cy (Fin.last m) →
      (∀ k : Fin m, E (cy k.castSucc) (cy k.succ)) →
      0 ≤ ∑ k : Fin m, w (cy k.castSucc) (cy k.succ) := by
    -- Strong induction on m: split any non-simple cycle into two shorter cycles
    suffices ∀ (N m : ℕ), m ≤ N → ∀ (cy : Fin (m + 1) → V),
        0 < m → cy 0 = cy (Fin.last m) →
        (∀ k : Fin m, E (cy k.castSucc) (cy k.succ)) →
        0 ≤ ∑ k : Fin m, w (cy k.castSucc) (cy k.succ) from
      fun m cy hm0 hce hE => this m m le_rfl cy hm0 hce hE
    intro N
    induction N with
    | zero => intro m hm _ hm0; omega
    | succ N ih =>
      intro m hm cy hm0 hce hE
      by_cases hsim : ∀ a b : Fin m, cy a.castSucc = cy b.castSucc → a = b
      · -- Simple cycle: push small ε > 0 around cy and apply variational inequality
        let slack (k : Fin m) : ℝ :=
          match cy k.castSucc, cy k.succ with
          | .inl i, .inr j => c i j - P.ofLp (i, j)
          | .inr j, .inl i => P.ofLp (i, j)
          | _, _ => 0
        have hslack_pos (k : Fin m) : 0 < slack k := by
          have hk := hE k; dsimp only [slack, E] at hk ⊢
          cases hu : cy k.castSucc <;> cases hv : cy k.succ <;> simp only [hu, hv] at hk ⊢
          · linarith
          · exact hk
        have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
        let ε : ℝ := (Finset.univ.inf' hne_m slack) / 2
        have hε_pos : 0 < ε := by
          have := (Finset.lt_inf'_iff hne_m).mpr fun k _ => hslack_pos k; dsimp only [ε]; linarith
        have hε_le (k : Fin m) : ε ≤ slack k := by
          have := Finset.inf'_le (f := slack) (Finset.mem_univ k)
          dsimp only [ε]; linarith [hslack_pos k]
        let fwd (i j : Fin d) : Prop := ∃ k : Fin m, cy k.castSucc = .inl i ∧ cy k.succ = .inr j
        let bwd (i j : Fin d) : Prop := ∃ k : Fin m, cy k.castSucc = .inr j ∧ cy k.succ = .inl i
        let Z : FlowVec d := WithLp.toLp 2 fun e : Fin d × Fin d =>
          P.ofLp e + (if fwd e.1 e.2 then ε else 0) - (if bwd e.1 e.2 then ε else 0)
        have hZ_mem : Z ∈ flowPolytope ρ U := by
          refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
          · dsimp only [Z]
            by_cases hf : fwd i j <;> by_cases hb : bwd i j
            · simp only [hf, hb, ↓reduceIte, add_sub_cancel_right]; exact hP_mem.1 i j
            · have ⟨k, hka, hkb⟩ := hf
              have hk := hε_le k; dsimp only [slack] at hk; rw [hka, hkb] at hk
              simp only [hf, hb, ↓reduceIte, sub_zero]
              exact ⟨by linarith [(hP_mem.1 i j).1], by linarith⟩
            · have ⟨k, hka, hkb⟩ := hb
              have hk := hε_le k; dsimp only [slack] at hk; rw [hka, hkb] at hk
              simp only [hf, hb, ↓reduceIte, add_zero]
              exact ⟨by linarith, by linarith [(hP_mem.1 i j).2]⟩
            · simp only [hf, hb, ↓reduceIte, add_zero, sub_zero]; exact hP_mem.1 i j
          · -- Row sum preserved (same simple-cycle argument as in flowPolytope_l1_near)
            have hdiff : (∑ j : Fin d, ((if fwd i j then ε else 0) - (if bwd i j then ε else 0))) =
                0 := by
              rw [Finset.sum_sub_distrib]
              by_cases hvis : ∃ k : Fin m, cy k.castSucc = .inl i
              · obtain ⟨k0, hk0⟩ := hvis
                have hnext : ∃ j0 : Fin d, cy k0.succ = .inr j0 := by
                  have h := hE k0; rw [hk0] at h
                  cases hs : cy k0.succ with
                  | inl _ => rw [hs] at h; exact False.elim h
                  | inr j0 => exact ⟨j0, rfl⟩
                obtain ⟨j0, hj0⟩ := hnext
                let k1 : Fin m := if h0 : k0.val = 0 then ⟨m - 1, by omega⟩
                  else ⟨k0.val - 1, by omega⟩
                have hk1s : cy k1.succ = .inl i := by
                  dsimp only [k1]; split_ifs with h0
                  · have hlast : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m :=
                      Fin.ext (by simp; omega)
                    rw [hlast, ← hce]
                    have : k0.castSucc = 0 := Fin.ext (by simp [h0])
                    rwa [← this]
                  · have : (⟨k0.val - 1, by omega⟩ : Fin m).succ = k0.castSucc :=
                      Fin.ext (by simp; omega)
                    rwa [this]
                have hprev : ∃ j1 : Fin d, cy k1.castSucc = .inr j1 := by
                  have h := hE k1; rw [hk1s] at h
                  cases hp' : cy k1.castSucc with
                  | inl _ => rw [hp'] at h; exact False.elim h
                  | inr j1 => exact ⟨j1, rfl⟩
                obtain ⟨j1, hj1⟩ := hprev
                have hfeq (j : Fin d) : fwd i j ↔ j = j0 :=
                  ⟨fun ⟨k, hka, hkb⟩ => by
                    have := hsim k k0 (hka.trans hk0.symm); subst this
                    exact Sum.inr.inj (hkb.symm.trans hj0), fun h => h ▸ ⟨k0, hk0, hj0⟩⟩
                have hbeq (j : Fin d) : bwd i j ↔ j = j1 :=
                  ⟨fun ⟨k, hka, hkb⟩ => by
                    have hkk1 : k = k1 := by
                      by_cases hlast : k.val + 1 = m
                      · have hce' : cy k.succ = cy (⟨0, hm0⟩ : Fin m).castSucc := by
                          have : k.succ = Fin.last m := Fin.ext hlast
                          rw [this, ← hce]; rfl
                        have hk0_eq : k0 = ⟨0, hm0⟩ :=
                          hsim k0 ⟨0, hm0⟩ (hk0.trans (hkb.symm.trans hce'))
                        apply Fin.ext; dsimp only [k1]; simp [hk0_eq]; omega
                      · let kn : Fin m := ⟨k.val + 1, by omega⟩
                        have hkn : cy kn.castSucc = .inl i := hkb
                        have hval : k.val + 1 = k0.val :=
                          congrArg Fin.val (hsim kn k0 (hkn.trans hk0.symm))
                        apply Fin.ext; dsimp only [k1]; split_ifs with h0 <;> (dsimp only; omega)
                    subst hkk1; exact Sum.inr.inj (hka.symm.trans hj1), fun h => h ▸ ⟨k1, hj1,
                      hk1s⟩⟩
                simp only [hfeq, hbeq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
              · have hnf (j : Fin d) : ¬ fwd i j := fun ⟨k, hka, _⟩ => hvis ⟨k, hka⟩
                have hnb (j : Fin d) : ¬ bwd i j := by
                  rintro ⟨k, _, hkb⟩
                  by_cases hlast : k.val + 1 = m
                  · apply hvis; refine ⟨⟨0, hm0⟩, ?_⟩
                    have : k.succ = Fin.last m := Fin.ext hlast
                    rw [this] at hkb; exact hce.trans hkb
                  · exact hvis ⟨⟨k.val + 1, by omega⟩, hkb⟩
                simp [hnf, hnb]
            have hsumZ : (∑ j : Fin d, Z.ofLp (i, j)) =
                (∑ j : Fin d, P.ofLp (i, j)) +
                  ∑ j : Fin d, ((if fwd i j then ε else 0) - (if bwd i j then ε else 0)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by dsimp only [Z]; ring
            rw [hsumZ, hdiff, add_zero, hP_mem.2.1 i]
          · have hdiff : (∑ i : Fin d, ((if fwd i j then ε else 0) - (if bwd i j then ε else 0))) =
                0 := by
              rw [Finset.sum_sub_distrib]
              by_cases hvis : ∃ k : Fin m, cy k.castSucc = .inr j
              · obtain ⟨k0, hk0⟩ := hvis
                have hnext : ∃ i0 : Fin d, cy k0.succ = .inl i0 := by
                  have h := hE k0; rw [hk0] at h
                  cases hs : cy k0.succ with
                  | inl i0 => exact ⟨i0, rfl⟩
                  | inr _ => rw [hs] at h; exact False.elim h
                obtain ⟨i0, hi0⟩ := hnext
                let k1 : Fin m := if h0 : k0.val = 0 then ⟨m - 1, by omega⟩
                  else ⟨k0.val - 1, by omega⟩
                have hk1s : cy k1.succ = .inr j := by
                  dsimp only [k1]; split_ifs with h0
                  · have hlast : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m :=
                      Fin.ext (by simp; omega)
                    rw [hlast, ← hce]
                    have : k0.castSucc = 0 := Fin.ext (by simp [h0])
                    rwa [← this]
                  · have : (⟨k0.val - 1, by omega⟩ : Fin m).succ = k0.castSucc :=
                      Fin.ext (by simp; omega)
                    rwa [this]
                have hprev : ∃ i1 : Fin d, cy k1.castSucc = .inl i1 := by
                  have h := hE k1; rw [hk1s] at h
                  cases hp' : cy k1.castSucc with
                  | inl i1 => exact ⟨i1, rfl⟩
                  | inr _ => rw [hp'] at h; exact False.elim h
                obtain ⟨i1, hi1⟩ := hprev
                have hbeq (i : Fin d) : bwd i j ↔ i = i0 :=
                  ⟨fun ⟨k, hka, hkb⟩ => by
                    have := hsim k k0 (hka.trans hk0.symm); subst this
                    exact Sum.inl.inj (hkb.symm.trans hi0), fun h => h ▸ ⟨k0, hk0, hi0⟩⟩
                have hfeq (i : Fin d) : fwd i j ↔ i = i1 :=
                  ⟨fun ⟨k, hka, hkb⟩ => by
                    have hkk1 : k = k1 := by
                      by_cases hlast : k.val + 1 = m
                      · have hce' : cy k.succ = cy (⟨0, hm0⟩ : Fin m).castSucc := by
                          have : k.succ = Fin.last m := Fin.ext hlast
                          rw [this, ← hce]; rfl
                        have hk0_eq : k0 = ⟨0, hm0⟩ :=
                          hsim k0 ⟨0, hm0⟩ (hk0.trans (hkb.symm.trans hce'))
                        apply Fin.ext; dsimp only [k1]; simp [hk0_eq]; omega
                      · let kn : Fin m := ⟨k.val + 1, by omega⟩
                        have hkn : cy kn.castSucc = .inr j := hkb
                        have hval : k.val + 1 = k0.val :=
                          congrArg Fin.val (hsim kn k0 (hkn.trans hk0.symm))
                        apply Fin.ext; dsimp only [k1]; split_ifs with h0 <;> (dsimp only; omega)
                    subst hkk1; exact Sum.inl.inj (hka.symm.trans hi1), fun h => h ▸ ⟨k1, hi1,
                      hk1s⟩⟩
                simp only [hfeq, hbeq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
              · have hnb (i : Fin d) : ¬ bwd i j := fun ⟨k, hka, _⟩ => hvis ⟨k, hka⟩
                have hnf (i : Fin d) : ¬ fwd i j := by
                  rintro ⟨k, _, hkb⟩
                  by_cases hlast : k.val + 1 = m
                  · apply hvis; refine ⟨⟨0, hm0⟩, ?_⟩
                    have : k.succ = Fin.last m := Fin.ext hlast
                    rw [this] at hkb; exact hce.trans hkb
                  · exact hvis ⟨⟨k.val + 1, by omega⟩, hkb⟩
                simp [hnf, hnb]
            have hsumZ : (∑ i : Fin d, Z.ofLp (i, j)) =
                (∑ i : Fin d, P.ofLp (i, j)) +
                  ∑ i : Fin d, ((if fwd i j then ε else 0) - (if bwd i j then ε else 0)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by dsimp only [Z]; ring
            rw [hsumZ, hdiff, add_zero, hP_mem.2.2 j]
        have hvar := Cslib.inner_sub_metricProjection_le_zero
          (generalFlowPolytope_isComplete _ _ _) (generalFlowPolytope_convex _ _ _) 0 hZ_mem
        have hinner : ⟪P, Z - P⟫ = ε * ∑ k : Fin m, w (cy k.castSucc) (cy k.succ) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
          simp only [star_trivial]
          have h1 : (∑ i : Fin d, ∑ j : Fin d, (Z - P).ofLp (i, j) * P.ofLp (i, j)) =
              ε * ((∑ i : Fin d, ∑ j : Fin d, if fwd i j then P.ofLp (i, j) else 0) -
                (∑ i : Fin d, ∑ j : Fin d, if bwd i j then P.ofLp (i, j) else 0)) := by
            rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [WithLp.ofLp_sub, Pi.sub_apply, Z]
            by_cases hf : fwd i j <;> by_cases hb : bwd i j <;> simp [hf, hb]
          rw [h1]
          congr 1
          -- Match ∑_{i, j} fwd / bwd with ∑_{k : Fin m} w (cy k) (cy (k+1))
          have hfwd_sum : (∑ i : Fin d, ∑ j : Fin d, if fwd i j then P.ofLp (i, j) else 0) =
              ∑ k : Fin m, match cy k.castSucc, cy k.succ with
                | .inl i, .inr j => P.ofLp (i, j)
                | _, _ => 0 := by
            rw [← Fintype.sum_prod_type (f := fun e : Fin d × Fin d =>
              if fwd e.1 e.2 then P.ofLp e else 0)]
            have hbi : (∑ e : Fin d × Fin d, if fwd e.1 e.2 then P.ofLp e else 0) =
                ∑ k ∈ Finset.univ.filter (fun k : Fin m =>
                  match cy k.castSucc, cy k.succ with
                  | .inl _, .inr _ => true
                  | _, _ => false),
                  match cy k.castSucc, cy k.succ with
                  | .inl i, .inr j => P.ofLp (i, j)
                  | _, _ => 0 := by
              rw [← Finset.sum_filter]
              refine Finset.sum_bij
                (fun e he => (Finset.mem_filter.mp he).2.choose)
                (fun e he => by
                  have hc := (Finset.mem_filter.mp he).2.choose_spec
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hc.1, hc.2]⟩)
                (fun e1 he1 e2 he2 heq => by
                  have hc1 := (Finset.mem_filter.mp he1).2.choose_spec
                  have hc2 := (Finset.mem_filter.mp he2).2.choose_spec
                  rw [heq] at hc1
                  exact Prod.ext (Sum.inl.inj (hc1.1.symm.trans hc2.1))
                    (Sum.inr.inj (hc1.2.symm.trans hc2.2)))
                (fun k hk => by
                  have hf := (Finset.mem_filter.mp hk).2
                  cases h1 : cy k.castSucc <;> cases h2 : cy k.succ <;> simp [h1, h2] at hf
                  rename_i i j
                  have he : (i, j) ∈ Finset.univ.filter fun e : Fin d × Fin d => fwd e.1 e.2 :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, h1, h2⟩⟩
                  refine ⟨(i, j), he, ?_⟩
                  have hc := (Finset.mem_filter.mp he).2.choose_spec
                  exact hsim _ k (hc.1.trans h1.symm))
                (fun e he => by
                  have hc := (Finset.mem_filter.mp he).2.choose_spec
                  simp [hc.1, hc.2])
            rw [hbi, Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => by
              cases cy k.castSucc <;> cases cy k.succ <;> simp
          have hbwd_sum : (∑ i : Fin d, ∑ j : Fin d, if bwd i j then P.ofLp (i, j) else 0) =
              ∑ k : Fin m, match cy k.castSucc, cy k.succ with
                | .inr j, .inl i => P.ofLp (i, j)
                | _, _ => 0 := by
            rw [← Fintype.sum_prod_type (f := fun e : Fin d × Fin d =>
              if bwd e.1 e.2 then P.ofLp e else 0)]
            have hbi : (∑ e : Fin d × Fin d, if bwd e.1 e.2 then P.ofLp e else 0) =
                ∑ k ∈ Finset.univ.filter (fun k : Fin m =>
                  match cy k.castSucc, cy k.succ with
                  | .inr _, .inl _ => true
                  | _, _ => false),
                  match cy k.castSucc, cy k.succ with
                  | .inr j, .inl i => P.ofLp (i, j)
                  | _, _ => 0 := by
              rw [← Finset.sum_filter]
              refine Finset.sum_bij
                (fun e he => (Finset.mem_filter.mp he).2.choose)
                (fun e he => by
                  have hc := (Finset.mem_filter.mp he).2.choose_spec
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hc.1, hc.2]⟩)
                (fun e1 he1 e2 he2 heq => by
                  have hc1 := (Finset.mem_filter.mp he1).2.choose_spec
                  have hc2 := (Finset.mem_filter.mp he2).2.choose_spec
                  rw [heq] at hc1
                  exact Prod.ext (Sum.inl.inj (hc1.2.symm.trans hc2.2))
                    (Sum.inr.inj (hc1.1.symm.trans hc2.1)))
                (fun k hk => by
                  have hf := (Finset.mem_filter.mp hk).2
                  cases h1 : cy k.castSucc <;> cases h2 : cy k.succ <;> simp [h1, h2] at hf
                  rename_i j i
                  have he : (i, j) ∈ Finset.univ.filter fun e : Fin d × Fin d => bwd e.1 e.2 :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, h1, h2⟩⟩
                  refine ⟨(i, j), he, ?_⟩
                  have hc := (Finset.mem_filter.mp he).2.choose_spec
                  exact hsim _ k (hc.1.trans h1.symm))
                (fun e he => by
                  have hc := (Finset.mem_filter.mp he).2.choose_spec
                  simp [hc.1, hc.2])
            rw [hbi, Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => by
              cases cy k.castSucc <;> cases cy k.succ <;> simp
          rw [hfwd_sum, hbwd_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by
            cases cy k.castSucc <;> cases cy k.succ <;> simp [w]
        rw [zero_sub, inner_neg_left, neg_nonpos] at hvar
        change 0 ≤ ⟪P, Z - P⟫ at hvar
        rw [hinner] at hvar
        exact nonneg_of_mul_nonneg_right hvar hε_pos
      · -- Non-simple cycle: split at a repeated vertex into two strictly shorter cycles
        push Not at hsim
        obtain ⟨a, b, hab_eq, hab_ne⟩ := hsim
        have hpair : ∃ i j : Fin m, i.val < j.val ∧ cy i.castSucc = cy j.castSucc := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
          · exact ⟨a, b, hlt, hab_eq⟩
          · exact ⟨b, a, hgt, hab_eq.symm⟩
        obtain ⟨i, j, hij, hij_eq⟩ := hpair
        let m1 := j.val - i.val
        let m2 := m - m1
        have hm1_pos : 0 < m1 := by omega
        have hm2_pos : 0 < m2 := by omega
        let cy1 : Fin (m1 + 1) → V := fun t => cy ⟨i.val + t.val, by omega⟩
        let cy2 : Fin (m2 + 1) → V := fun t =>
          if h : t.val < i.val then cy ⟨t.val, by omega⟩
          else cy ⟨t.val + m1, by omega⟩
        have h1 : 0 ≤ ∑ k : Fin m1, w (cy1 k.castSucc) (cy1 k.succ) := by
          refine ih m1 (by omega) cy1 hm1_pos ?_ ?_
          · have ha : (⟨i.val + 0, by omega⟩ : Fin (m + 1)) = i.castSucc := Fin.ext (by simp)
            have hb : (⟨i.val + m1, by omega⟩ : Fin (m + 1)) = j.castSucc :=
              Fin.ext (by simp [m1]; omega)
            dsimp only [cy1, Fin.val_zero, Fin.val_last]
            rw [ha, hb]; exact hij_eq
          · intro k; exact hE ⟨i.val + k.val, by omega⟩
        have h2 : 0 ≤ ∑ k : Fin m2, w (cy2 k.castSucc) (cy2 k.succ) := by
          refine ih m2 (by omega) cy2 hm2_pos ?_ ?_
          · dsimp only [cy2]
            have hnot : ¬ (Fin.last m2).val < i.val := by simp [m2, m1]; omega
            rw [dite_eq_right_of_eq_false (eq_false hnot)]
            by_cases h0 : (0 : Fin (m2 + 1)).val < i.val
            · rw [dite_eq_left_of_eq_true (eq_true h0)]
              have ha : (⟨(0 : Fin (m2 + 1)).val, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
              have hb : (⟨(Fin.last m2).val + m1, by omega⟩ : Fin (m + 1)) = Fin.last m :=
                Fin.ext (by simp [m2, m1]; omega)
              rw [ha, hb]; exact hce
            · rw [dite_eq_right_of_eq_false (eq_false h0)]
              have hi0 : i.val = 0 := by simp at h0; omega
              have ha : (⟨(0 : Fin (m2 + 1)).val + m1, by omega⟩ : Fin (m + 1)) = j.castSucc :=
                Fin.ext (by simp [m1, hi0])
              have hb : (⟨(Fin.last m2).val + m1, by omega⟩ : Fin (m + 1)) = Fin.last m :=
                Fin.ext (by simp [m2, m1]; omega)
              have hi_eq : i.castSucc = 0 := Fin.ext (by simp [hi0])
              rw [ha, hb, ← hij_eq, hi_eq]; exact hce
          · intro k
            dsimp only [cy2, Fin.val_castSucc, Fin.val_succ]
            by_cases hk : k.val + 1 < i.val
            · have hk1 : k.val < i.val := by omega
              simp only [hk1, hk, ↓reduceDIte]
              exact hE ⟨k.val, by omega⟩
            · by_cases hk1 : k.val < i.val
              · simp only [hk1, hk, ↓reduceDIte]
                have hkj : (⟨k.val + 1 + m1, by omega⟩ : Fin (m + 1)) = j.castSucc :=
                  Fin.ext (by simp [m1]; omega)
                have hki : (⟨k.val + 1, by omega⟩ : Fin (m + 1)) = i.castSucc :=
                  Fin.ext (by simp; omega)
                rw [hkj, ← hij_eq, ← hki]
                exact hE ⟨k.val, by omega⟩
              · simp only [hk1, hk, ↓reduceDIte]
                have hstep : (⟨k.val + 1 + m1, by omega⟩ : Fin (m + 1)) =
                    (⟨k.val + m1, by omega⟩ : Fin m).succ := Fin.ext (by simp; omega)
                rw [hstep]
                exact hE ⟨k.val + m1, by omega⟩
        have hsplit_sum : (∑ k : Fin m, w (cy k.castSucc) (cy k.succ)) =
            (∑ k : Fin m1, w (cy1 k.castSucc) (cy1 k.succ)) +
            (∑ k : Fin m2, w (cy2 k.castSucc) (cy2 k.succ)) := by
          have h1eq : (∑ k : Fin m1, w (cy1 k.castSucc) (cy1 k.succ)) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin m => i.val ≤ k.val ∧ k.val < j.val),
                w (cy k.castSucc) (cy k.succ) := by
            refine Finset.sum_bij (fun k _ => ⟨i.val + k.val, by omega⟩)
              (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
              (fun k1 _ k2 _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
              (fun k hk => by
                have h := (Finset.mem_filter.mp hk).2
                exact ⟨⟨k.val - i.val, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
              (fun k _ => by dsimp only [cy1, Fin.val_castSucc, Fin.val_succ]; congr 2)
          have h2eq : (∑ k : Fin m2, w (cy2 k.castSucc) (cy2 k.succ)) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin m => ¬ (i.val ≤ k.val ∧ k.val < j.val)),
                w (cy k.castSucc) (cy k.succ) := by
            refine Finset.sum_bij
              (fun k _ => if h : k.val < i.val then ⟨k.val, by omega⟩ else ⟨k.val + m1, by omega⟩)
              (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by split_ifs <;> simp <;> omega⟩)
              (fun k1 _ k2 _ h => Fin.ext (by
                split_ifs at h with h1 h2 h2 <;> have hv :=
                  congrArg Fin.val h <;> dsimp at hv <;> omega))
              (fun k hk => by
                have h := (Finset.mem_filter.mp hk).2
                by_cases hki : k.val < i.val
                · refine ⟨⟨k.val, by omega⟩, Finset.mem_univ _, by simp [hki]⟩
                · refine ⟨⟨k.val - m1, by omega⟩, Finset.mem_univ _, ?_⟩
                  have hnot : ¬ (k.val - m1 < i.val) := by omega
                  simp only [hnot, ↓reduceDIte]; ext; dsimp; omega)
              (fun k _ => by
                dsimp only [cy2, Fin.val_castSucc, Fin.val_succ]
                by_cases hk : k.val + 1 < i.val
                · have hk1 : k.val < i.val := by omega
                  simp only [hk1, hk, ↓reduceDIte]; rfl
                · by_cases hk1 : k.val < i.val
                  · simp only [hk1, hk, ↓reduceDIte]
                    have hkj : (⟨k.val + 1 + m1, by omega⟩ : Fin (m + 1)) = j.castSucc :=
                      Fin.ext (by simp [m1]; omega)
                    have hki : (⟨k.val + 1, by omega⟩ : Fin (m + 1)) = i.castSucc :=
                      Fin.ext (by simp; omega)
                    rw [hkj, ← hij_eq, ← hki]; rfl
                  · simp only [hk1, hk, ↓reduceDIte]
                    have hstep : k.val + 1 + m1 = (k.val + m1) + 1 := by omega
                    congr 2; ext; dsimp; omega)
          rw [h1eq, h2eq, Finset.sum_filter_add_sum_filter_not]
        linarith
  -- Bellman-Ford 2d-step shortest-path potential π(k, v)
  by_cases hd0 : d = 0
  · subst hd0
    exact ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun j => Fin.elim0 j, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      by simp⟩
  have hneV : (Finset.univ : Finset V).Nonempty := ⟨.inl ⟨0, Nat.pos_of_ne_zero hd0⟩, mem_univ _⟩
  let bfN : ℕ → V → ℝ := fun k =>
    Nat.rec (fun _ => 0) (fun _ prev v =>
      min (prev v) (Finset.univ.inf' hneV fun u : V => if E u v then prev u + w u v else 0)) k
  have hbf_le_zero : ∀ k v, bfN k v ≤ 0 := by
    intro k
    induction k with
    | zero => intro v; exact le_rfl
    | succ k ih => intro v; exact (min_le_left _ _).trans (ih v)
  have hbf_ge_neg : ∀ (k : ℕ) (v : V), -(k : ℝ) ≤ bfN k v := by
    intro k
    induction k with
    | zero => intro v; simp [bfN]
    | succ k ih =>
      intro v
      refine le_min (by have := ih v; push_cast; linarith) ?_
      rw [Finset.le_inf'_iff]
      intro u _
      split_ifs with hEuv
      · have := ih u; have := (hw_bnd u v).1; push_cast; linarith
      · push_cast; linarith
  have hbf_mono : ∀ k v, bfN (k + 1) v ≤ bfN k v := fun _ _ => min_le_left _ _
  have hbf_edge : ∀ k u v, E u v → bfN (k + 1) v ≤ bfN k u + w u v := fun k u v huv => by
    refine (min_le_right _ _).trans ?_
    calc Finset.univ.inf' hneV (fun u' : V => if E u' v then bfN k u' + w u' v else 0)
        ≤ (if E u v then bfN k u + w u v else 0) := Finset.inf'_le _ (Finset.mem_univ u)
      _ = bfN k u + w u v := by simp [huv]
  -- Every bfN k v is achieved by a valid walk of length ≤ k ending at v
  have hbf_walk : ∀ k v, ∃ (len : ℕ) (path : Fin (len + 1) → V),
      len ≤ k ∧ path (Fin.last len) = v ∧
      (∀ t : Fin len, E (path t.castSucc) (path t.succ)) ∧
      (∑ t : Fin len, w (path t.castSucc) (path t.succ)) = bfN k v := by
    intro k
    induction k with
    | zero =>
      intro v
      exact ⟨0, fun _ => v, le_rfl, rfl, fun t => Fin.elim0 t, by simp [bfN]⟩
    | succ k ih =>
      intro v
      let mVal := Finset.univ.inf' hneV fun u : V => if E u v then bfN k u + w u v else 0
      rcases le_total (bfN k v) mVal with hmin | hmin
      · obtain ⟨len, path, hle, hend, hEp, hsum⟩ := ih v
        exact ⟨len, path, by omega, hend, hEp, by
          change _ = min (bfN k v) mVal; rw [min_eq_left hmin]; exact hsum⟩
      · obtain ⟨u, _, hu_eq⟩ := Finset.exists_mem_eq_inf' hneV
          (fun u : V => if E u v then bfN k u + w u v else 0)
        have hbf_eq : bfN (k + 1) v = if E u v then bfN k u + w u v else 0 := by
          change min (bfN k v) mVal = _; rw [min_eq_right hmin, ← hu_eq]
        by_cases hEuv : E u v
        · obtain ⟨len, path, hle, hend, hEp, hsum⟩ := ih u
          let path' : Fin (len + 1 + 1) → V := Fin.snoc path v
          refine ⟨len + 1, path', by omega, Fin.snoc_last _ _, fun t => ?_, ?_⟩
          · refine Fin.lastCases ?_ (fun t' => ?_) t
            · have hlast : (Fin.last len).succ = Fin.last (len + 1) := rfl
              rw [hlast]
              simpa [path', Fin.snoc_castSucc, Fin.snoc_last, hend] using hEuv
            · have h1 : path' t'.castSucc.castSucc = path t'.castSucc := by
                simp only [path', Fin.snoc_castSucc]
              have h2 : path' t'.castSucc.succ = path t'.succ := by
                change Fin.snoc (α := fun _ => V) path v t'.succ.castSucc = path t'.succ
                simp only [Fin.snoc_castSucc]
              rw [h1, h2]
              exact hEp t'
          · rw [Fin.sum_univ_castSucc]
            have hleft : (∑ t' : Fin len, w (path' t'.castSucc.castSucc) (path' t'.castSucc.succ)) =
                ∑ t' : Fin len, w (path t'.castSucc) (path t'.succ) :=
              Finset.sum_congr rfl fun t' _ => by
                simp only [path', Fin.snoc_castSucc, show t'.castSucc.succ =
                  t'.succ.castSucc from rfl]
            have hlast : (Fin.last len).succ = Fin.last (len + 1) := rfl
            rw [hleft, hsum, hlast]
            simp only [path', Fin.snoc_castSucc, Fin.snoc_last, hend, hbf_eq, hEuv, ↓reduceIte]
        · exact ⟨0, fun _ => v, Nat.zero_le _, rfl, fun t => Fin.elim0 t, by
            simp [hbf_eq, hEuv]⟩
  -- Any valid walk of length len ending at v has cost ≥ bfN len v
  have hwalk_ge : ∀ (len : ℕ) (path : Fin (len + 1) → V),
      (∀ t : Fin len, E (path t.castSucc) (path t.succ)) →
      bfN len (path (Fin.last len)) ≤ ∑ t : Fin len, w (path t.castSucc) (path t.succ) := by
    intro len
    induction len with
    | zero => intro path _; simp [bfN]
    | succ len ih =>
      intro path hEp
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (fun t => path t.castSucc) fun t => hEp t.castSucc
      have hedge := hbf_edge len (path (Fin.last len).castSucc) (path (Fin.last (len + 1)))
        (hEp (Fin.last len))
      have h1 : ∀ t : Fin len, t.castSucc.succ = t.succ.castSucc := fun _ => rfl
      have h2 : (Fin.last len).succ = Fin.last (len + 1) := rfl
      simp_rw [h1, h2]
      linarith
  -- Monotonicity: k₁ ≤ k₂ → bfN k₂ v ≤ bfN k₁ v
  have hbf_antitone : ∀ {k1 k2 : ℕ}, k1 ≤ k2 → ∀ v, bfN k2 v ≤ bfN k1 v := by
    intro k1 k2 hle v
    induction hle with
    | refl => exact le_rfl
    | step _ ih => exact (hbf_mono _ v).trans ih
  -- Convergence at 2 * d: bfN (2 * d + 1) v = bfN (2 * d) v!
  have hbf_conv (v : V) : bfN (2 * d) v ≤ bfN (2 * d + 1) v := by
    obtain ⟨len, path, hle, hend, hEp, hsum⟩ := hbf_walk (2 * d + 1) v
    by_cases hshort : len ≤ 2 * d
    · calc bfN (2 * d) v ≤ bfN len v := hbf_antitone hshort v
        _ = bfN len (path (Fin.last len)) := by rw [hend]
        _ ≤ ∑ t : Fin len, w (path t.castSucc) (path t.succ) := hwalk_ge len path hEp
        _ = bfN (2 * d + 1) v := hsum
    · have hlen_eq : len = 2 * d + 1 := by omega
      subst hlen_eq
      -- Pigeonhole on 2 * d + 2 vertices in V (card = 2 * d) gives a cycle of cost ≥ 0!
      have hcard_lt : Fintype.card V < Fintype.card (Fin (2 * d + 2)) := by
        simp [V]; omega
      obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt path hcard_lt
      have hpair : ∃ i j : Fin (2 * d + 2), i.val < j.val ∧ path i = path j := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
        · exact ⟨a, b, hlt, hab_eq⟩
        · exact ⟨b, a, hgt, hab_eq.symm⟩
      obtain ⟨i, j, hij, hij_eq⟩ := hpair
      let m1 := j.val - i.val
      let m2 := (2 * d + 1) - m1
      have hm1_pos : 0 < m1 := by omega
      have hm2_le : m2 ≤ 2 * d := by omega
      let cy : Fin (m1 + 1) → V := fun t => path ⟨i.val + t.val, by omega⟩
      have hcy_nn : 0 ≤ ∑ t : Fin m1, w (cy t.castSucc) (cy t.succ) := by
        refine hno_neg_cycle m1 cy hm1_pos ?_ fun t => hEp ⟨i.val + t.val, by omega⟩
        dsimp only [cy, Fin.val_zero, Fin.val_last]
        have ha : (⟨i.val + 0, by omega⟩ : Fin (2 * d + 2)) = i := Fin.ext (by simp)
        have hb : (⟨i.val + m1, by omega⟩ : Fin (2 * d + 2)) = j := Fin.ext (by simp [m1]; omega)
        rw [ha, hb]; exact hij_eq
      let path2 : Fin (m2 + 1) → V := fun t =>
        if h : t.val < i.val then path ⟨t.val, by omega⟩ else path ⟨t.val + m1, by omega⟩
      have hpath2_end : path2 (Fin.last m2) = v := by
        dsimp only [path2]
        have hnot : ¬ (Fin.last m2).val < i.val := by simp [m2, m1]; omega
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
        have hb : (⟨(Fin.last m2).val + m1, by omega⟩ : Fin (2 * d + 2)) = Fin.last (2 * d + 1) :=
          Fin.ext (by simp [m2, m1]; omega)
        rw [hb]; exact hend
      have hpath2_E : ∀ t : Fin m2, E (path2 t.castSucc) (path2 t.succ) := fun t => by
        dsimp only [path2, Fin.val_castSucc, Fin.val_succ]
        by_cases ht : t.val + 1 < i.val
        · have ht1 : t.val < i.val := by omega
          simp only [ht1, ht, ↓reduceDIte]; exact hEp ⟨t.val, by omega⟩
        · by_cases ht1 : t.val < i.val
          · simp only [ht1, ht, ↓reduceDIte]
            have hj_eq : (⟨t.val + 1 + m1, by omega⟩ : Fin (2 * d + 2)) = j :=
              Fin.ext (by simp [m1]; omega)
            have hi_eq : (⟨t.val + 1, by omega⟩ : Fin (2 * d + 2)) = i :=
              Fin.ext (by simp; omega)
            have hpath : path ⟨t.val + 1 + m1, by omega⟩ = path ⟨t.val + 1, by omega⟩ :=
              (congrArg path hj_eq).trans (hij_eq.symm.trans (congrArg path hi_eq.symm))
            rw [hpath]
            exact hEp ⟨t.val, by omega⟩
          · simp only [ht1, ht, ↓reduceDIte]
            have ha : (⟨t.val + m1, by omega⟩ : Fin (2 * d + 2)) =
                (⟨t.val + m1, by omega⟩ : Fin (2 * d + 1)).castSucc := Fin.ext rfl
            have hb : (⟨t.val + 1 + m1, by omega⟩ : Fin (2 * d + 2)) =
                (⟨t.val + m1, by omega⟩ : Fin (2 * d + 1)).succ := Fin.ext (by simp; omega)
            rw [ha, hb]
            exact hEp ⟨t.val + m1, by omega⟩
      have hsplit : (∑ t : Fin (2 * d + 1), w (path t.castSucc) (path t.succ)) =
          (∑ t : Fin m1, w (cy t.castSucc) (cy t.succ)) +
          (∑ t : Fin m2, w (path2 t.castSucc) (path2 t.succ)) := by
        have h1eq : (∑ t : Fin m1, w (cy t.castSucc) (cy t.succ)) =
            ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * d + 1) => i.val ≤ t.val ∧ t.val < j.val),
              w (path t.castSucc) (path t.succ) := by
          refine Finset.sum_bij (fun t _ => ⟨i.val + t.val, by omega⟩)
            (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
            (fun t1 _ t2 _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun t ht => by
              have h := (Finset.mem_filter.mp ht).2
              exact ⟨⟨t.val - i.val, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
            (fun t _ => by dsimp only [cy, Fin.val_castSucc, Fin.val_succ]; congr 2)
        have h2eq : (∑ t : Fin m2, w (path2 t.castSucc) (path2 t.succ)) =
            ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * d + 1) => ¬ (i.val ≤ t.val ∧ t.val < j.val)),
              w (path t.castSucc) (path t.succ) := by
          refine Finset.sum_bij
            (fun t _ => if h : t.val < i.val then ⟨t.val, by omega⟩ else ⟨t.val + m1, by omega⟩)
            (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by split_ifs <;> simp <;> omega⟩)
            (fun t1 _ t2 _ h => Fin.ext (by
              split_ifs at h with h1 h2 h2 <;> have hv :=
                congrArg Fin.val h <;> dsimp at hv <;> omega))
            (fun t ht => by
              have h := (Finset.mem_filter.mp ht).2
              by_cases hti : t.val < i.val
              · exact ⟨⟨t.val, by omega⟩, Finset.mem_univ _, by simp [hti]⟩
              · refine ⟨⟨t.val - m1, by omega⟩, Finset.mem_univ _, ?_⟩
                have hnot : ¬ (t.val - m1 < i.val) := by omega
                simp only [hnot, ↓reduceDIte]; ext; dsimp; omega)
            (fun t _ => by
              dsimp only [path2, Fin.val_castSucc, Fin.val_succ]
              by_cases ht : t.val + 1 < i.val
              · have ht1 : t.val < i.val := by omega
                simp only [ht1, ht, ↓reduceDIte]; rfl
              · by_cases ht1 : t.val < i.val
                · simp only [ht1, ht, ↓reduceDIte]
                  have hj_eq : (⟨t.val + 1 + m1, by omega⟩ : Fin (2 * d + 2)) = j :=
                    Fin.ext (by simp [m1]; omega)
                  have hi_eq : (⟨t.val + 1, by omega⟩ : Fin (2 * d + 2)) = i :=
                    Fin.ext (by simp; omega)
                  have hpath : path ⟨t.val + 1 + m1, by omega⟩ = path ⟨t.val + 1, by omega⟩ :=
                    (congrArg path hj_eq).trans (hij_eq.symm.trans (congrArg path hi_eq.symm))
                  rw [hpath]; rfl
                · simp only [ht1, ht, ↓reduceDIte]
                  have hstep : t.val + 1 + m1 = (t.val + m1) + 1 := by omega
                  congr 2; ext; dsimp; omega)
        rw [h1eq, h2eq, Finset.sum_filter_add_sum_filter_not]
      have hshort_le : bfN (2 * d) v ≤ ∑ t : Fin m2, w (path2 t.castSucc) (path2 t.succ) := by
        calc bfN (2 * d) v ≤ bfN m2 v := hbf_antitone hm2_le v
          _ = bfN m2 (path2 (Fin.last m2)) := by rw [hpath2_end]
          _ ≤ ∑ t : Fin m2, w (path2 t.castSucc) (path2 t.succ) := hwalk_ge m2 path2 hpath2_E
      linarith
  -- Read off bounded KKT multipliers α, β, γ from pot := bfN (2 * d)
  let pot : V → ℝ := bfN (2 * d)
  have hpot_edge (u v : V) (huv : E u v) : pot v ≤ pot u + w u v :=
    (hbf_conv v).trans (hbf_edge (2 * d) u v huv)
  let α : Fin d → ℝ := fun i => pot (.inl i)
  let β : Fin d → ℝ := fun j => -pot (.inr j)
  let γ : Fin d → Fin d → ℝ := fun i j => max 0 (-P.ofLp (i, j) - α i - β j)
  refine ⟨α, β, γ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨by simpa [α, pot] using hbf_ge_neg (2 * d) (.inl i), hbf_le_zero (2 * d) (.inl i)⟩
  · intro j
    have h1 := hbf_ge_neg (2 * d) (.inr j)
    have h2 := hbf_le_zero (2 * d) (.inr j)
    dsimp only [β, pot]; push_cast at h1; constructor <;> linarith
  · intro i j
    have h1 := hbf_ge_neg (2 * d) (.inl i)
    have h2 := hbf_le_zero (2 * d) (.inr j)
    have h3 := (hP_mem.1 i j).1
    dsimp only [γ, α, β, pot]; push_cast at h1
    exact ⟨le_max_left _ _, max_le (by positivity) (by linarith)⟩
  · intro i j
    dsimp only [γ]; linarith [le_max_right (0 : ℝ) (-P.ofLp (i, j) - α i - β j)]
  · -- Complementary slackness sums directly to 0!
    have hcs1 (i j : Fin d) : γ i j * (c i j - P.ofLp (i, j)) = 0 := by
      rcases (hP_mem.1 i j).2.eq_or_lt with heq | hlt
      · rw [heq, sub_self, mul_zero]
      · have hpi := hpot_edge (.inl i) (.inr j) hlt
        dsimp only [w] at hpi
        have hγ0 : γ i j = 0 := max_eq_left (by dsimp only [α, β]; linarith)
        rw [hγ0, zero_mul]
    have hcs2 (i j : Fin d) : (P.ofLp (i, j) + α i + β j + γ i j) * P.ofLp (i, j) = 0 := by
      rcases (hP_mem.1 i j).1.eq_or_lt with heq | hpos
      · rw [← heq, mul_zero]
      · have hpi := hpot_edge (.inr j) (.inl i) hpos
        dsimp only [w] at hpi
        have hγeq : γ i j = -P.ofLp (i, j) - α i - β j :=
          max_eq_right (by dsimp only [α, β]; linarith)
        rw [hγeq]; ring
    have hsum_zero : (∑ i : Fin d, ∑ j : Fin d,
        ((P.ofLp (i, j) + α i + β j + γ i j) * P.ofLp (i, j) +
          γ i j * (c i j - P.ofLp (i, j)))) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hcs2 i j, hcs1 i j,
        add_zero]
    have hexpand : (∑ i : Fin d, ∑ j : Fin d,
        ((P.ofLp (i, j) + α i + β j + γ i j) * P.ofLp (i, j) +
          γ i j * (c i j - P.ofLp (i, j)))) =
        (∑ i : Fin d, ∑ j : Fin d, P.ofLp (i, j) ^ 2) +
        (∑ i : Fin d, α i * p i) + (∑ j : Fin d, β j * q j) +
        (∑ i : Fin d, ∑ j : Fin d, γ i j * c i j) := by
      have hterm (i j : Fin d) :
          (P.ofLp (i, j) + α i + β j + γ i j) * P.ofLp (i, j) + γ i j * (c i j - P.ofLp (i, j)) =
          P.ofLp (i, j) ^ 2 + α i * P.ofLp (i, j) + β j * P.ofLp (i, j) + γ i j * c i j := by ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hα : (∑ i : Fin d, ∑ j : Fin d, α i * P.ofLp (i, j)) = ∑ i : Fin d, α i * p i := by
        refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hP_mem.2.1 i]
      have hβ : (∑ i : Fin d, ∑ j : Fin d, β j * P.ofLp (i, j)) = ∑ j : Fin d, β j * q j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, hP_mem.2.2 j]
      rw [hα, hβ]
    linarith

/-- **Quantitative KKT primal-dual certificate soundness** for `flowJoint ρ U`:
if `Phat : FlowVec d` approximately lies in `flowPolytope ρ U` (`0 ≤ Phat ≤ c`, row/col residuals
within `δ_marg`) and `(α, β, γ)` (`γ ≥ 0`) satisfies approximate dual feasibility and duality gap
`ε_gap`, then `‖Phat - flowJoint ρ U‖ ^ 2 ≤ (4 d + 1) * δ_marg + ε_gap + ε_feas`. -/
theorem flowJoint_norm_sq_sub_le_of_kkt {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) (U : unitaryGroup (Fin d) ℂ)
    (Phat : FlowVec d) (hPhat_nn : ∀ i j, 0 ≤ Phat.ofLp (i, j))
    (hPhat_cap : ∀ i j, Phat.ofLp (i, j) ≤ 3 * ‖(U : Matrix (Fin d) (Fin d) ℂ) j i‖)
    {δ_marg ε_feas ε_gap : ℝ}
    (hmarg : (∑ i : Fin d, |(∑ j, Phat.ofLp (i, j)) - (ρ i i).re|) +
      (∑ j : Fin d, |(∑ i, Phat.ofLp (i, j)) -
        (((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re|) ≤ δ_marg)
    (α β : Fin d → ℝ) (γ : Fin d → Fin d → ℝ) (hγ_nn : ∀ i j, 0 ≤ γ i j)
    (hfeas : ∀ i j, -ε_feas ≤ Phat.ofLp (i, j) + α i + β j + γ i j)
    (hgap : (∑ i : Fin d, ∑ j : Fin d, Phat.ofLp (i, j) ^ 2) +
      (∑ i : Fin d, α i * (ρ i i).re) +
      (∑ j : Fin d, β j *
        (((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re) +
      (∑ i : Fin d, ∑ j : Fin d, γ i j * (3 * ‖(U : Matrix (Fin d) (Fin d) ℂ) j i‖)) ≤ ε_gap) :
    ‖Phat - flowJoint ρ U‖ ^ 2 ≤ (4 * d + 1 : ℝ) * δ_marg + ε_gap + ε_feas := by
  set P := flowJoint ρ U
  have hP_mem := flowJoint_mem hρ U
  let p : Fin d → ℝ := fun i => (ρ i i).re
  let q : Fin d → ℝ := fun j =>
    (((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re
  let c : Fin d → Fin d → ℝ := fun i j => 3 * ‖(U : Matrix (Fin d) (Fin d) ℂ) j i‖
  -- Step 1: Nearby feasible point Q ∈ flowPolytope ρ U via flowPolytope_l1_near
  have hPhat_in : Phat ∈ generalFlowPolytope (fun i => ∑ j, Phat.ofLp (i, j))
      (fun j => ∑ i, Phat.ofLp (i, j)) c :=
    ⟨fun i j => ⟨hPhat_nn i j, hPhat_cap i j⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨Q, hQ_mem, hQ_l1⟩ := flowPolytope_l1_near hPhat_in (flowPolytope_nonempty hρ U)
  have hQ_dist : ‖Q - Phat‖ ≤ (4 * d + 1 : ℝ) * δ_marg := by
    have hl2_le : ‖Q - Phat‖ ≤ ∑ i : Fin d, ∑ j : Fin d, |Q.ofLp (i, j) - Phat.ofLp (i, j)| := by
      have hsq : ‖Q - Phat‖ ^ 2 ≤
          (∑ i : Fin d, ∑ j : Fin d, |Q.ofLp (i, j) - Phat.ofLp (i, j)|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        calc ∑ i : Fin d, ∑ j : Fin d, ‖(Q - Phat).ofLp (i, j)‖ ^ 2
            = ∑ e : Fin d × Fin d, |Q.ofLp e - Phat.ofLp e| ^ 2 := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                simp [Real.norm_eq_abs]
          _ ≤ (∑ e : Fin d × Fin d, |Q.ofLp e - Phat.ofLp e|) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
          _ = (∑ i : Fin d, ∑ j : Fin d, |Q.ofLp (i, j) - Phat.ofLp (i, j)|) ^ 2 := by
              rw [Fintype.sum_prod_type]
      exact le_of_sq_le_sq hsq
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hzero_c : (∑ i : Fin d, ∑ j : Fin d, |c i j - c i j|) = 0 := by simp
    have hsym_m : (∑ i : Fin d, |p i - ∑ j, Phat.ofLp (i, j)|) +
        (∑ j : Fin d, |q j - ∑ i, Phat.ofLp (i, j)|) ≤ δ_marg := by
      simpa only [abs_sub_comm] using hmarg
    rw [hzero_c, add_zero] at hQ_l1
    exact hl2_le.trans (hQ_l1.trans (mul_le_mul_of_nonneg_left hsym_m (by positivity)))
  -- Step 2: Variational inequality for P = metricProjection K 0 gives ‖P‖^2 ≤ ⟪P, Phat⟫ + ‖Q -
  -- Phat‖
  have hP_sq : ‖P‖ ^ 2 ≤ ⟪P, Phat⟫ + (4 * d + 1 : ℝ) * δ_marg := by
    have hv := Cslib.inner_sub_metricProjection_le_zero
      (generalFlowPolytope_isComplete _ _ _) (generalFlowPolytope_convex _ _ _) 0 hQ_mem
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hv
    change -(⟪P, Q⟫ - ‖P‖ ^ 2) ≤ 0 at hv
    have hrew : ⟪P, Q⟫ = ⟪P, Phat⟫ + ⟪P, Q - Phat⟫ := by rw [← inner_add_right, add_sub_cancel]
    have hcs : ⟪P, Q - Phat⟫ ≤ (4 * d + 1 : ℝ) * δ_marg := by
      calc ⟪P, Q - Phat⟫ ≤ ‖P‖ * ‖Q - Phat‖ := real_inner_le_norm _ _
        _ ≤ 1 * ((4 * d + 1 : ℝ) * δ_marg) :=
            mul_le_mul (norm_flowJoint_le_one hρ U) hQ_dist (norm_nonneg _) (by norm_num)
        _ = (4 * d + 1 : ℝ) * δ_marg := one_mul _
    linarith
  -- Step 3: Dual certificate gives ‖Phat‖^2 ≤ ⟪Phat, P⟫ + ε_gap + ε_feas
  have hPhat_sq : ‖Phat‖ ^ 2 ≤ ⟪Phat, P⟫ + ε_gap + ε_feas := by
    have hsum_feas :
        -ε_feas * (∑ i : Fin d, ∑ j : Fin d, P.ofLp (i, j)) ≤
          ∑ i : Fin d, ∑ j : Fin d, (Phat.ofLp (i, j) + α i + β j + γ i j) * P.ofLp (i, j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hfeas i j) (hP_mem.1 i j).1
    have hsumP : (∑ i : Fin d, ∑ j : Fin d, P.ofLp (i, j)) = 1 := by
      have hrow (i : Fin d) : (∑ j : Fin d, P.ofLp (i, j)) = (ρ i i).re := hP_mem.2.1 i
      simp_rw [hrow]; exact density_sum_diag hρ
    rw [hsumP, mul_one] at hsum_feas
    have hexp : (∑ i : Fin d, ∑ j : Fin d, (Phat.ofLp (i, j) + α i + β j + γ i j) * P.ofLp (i, j)) ≤
        ⟪Phat, P⟫ + (∑ i : Fin d, α i * p i) + (∑ j : Fin d, β j * q j) +
          (∑ i : Fin d, ∑ j : Fin d, γ i j * c i j) := by
      have hterm (i j : Fin d) :
          (Phat.ofLp (i, j) + α i + β j + γ i j) * P.ofLp (i, j) =
          P.ofLp (i, j) * Phat.ofLp (i, j) + α i * P.ofLp (i, j) + β j * P.ofLp (i, j) +
            γ i j * P.ofLp (i, j) := by ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hinner : (∑ i : Fin d, ∑ j : Fin d, P.ofLp (i, j) * Phat.ofLp (i, j)) = ⟪Phat, P⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
        simp [star_trivial]
      have hα : (∑ i : Fin d, ∑ j : Fin d, α i * P.ofLp (i, j)) = ∑ i : Fin d, α i * p i := by
        refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hP_mem.2.1 i]
      have hβ : (∑ i : Fin d, ∑ j : Fin d, β j * P.ofLp (i, j)) = ∑ j : Fin d, β j * q j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, hP_mem.2.2 j]
      have hγ : (∑ i : Fin d, ∑ j : Fin d, γ i j * P.ofLp (i, j)) ≤
          ∑ i : Fin d, ∑ j : Fin d, γ i j * c i j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hP_mem.1 i j).2 (hγ_nn i j)
      rw [hinner, hα, hβ]
      linarith
    have hnormPhat : ‖Phat‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, Phat.ofLp (i, j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [Real.norm_eq_abs, sq_abs]
    rw [hnormPhat]
    linarith
  have hnorm : ‖Phat - P‖ ^ 2 = ‖Phat‖ ^ 2 - 2 * ⟪Phat, P⟫ + ‖P‖ ^ 2 := norm_sub_sq_real Phat P
  rw [real_inner_comm Phat P] at hP_sq
  linarith

end Papers.arxiv_2403_02543
