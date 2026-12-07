module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Montserrat Casals‐Ruiz, Ilya Kazachkov,
   Mallika Roy, "Presentation of kernels of rational characters of right‐angled Artin groups",
   arXiv:2409.06315v1, https://arxiv.org/abs/2409.06315, DOI: https://doi.org/10.1112/blms.70090.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06315.Presentation

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Group

/-!
# Counterexamples for Discrepancies 1 & 3 and Joint Non-Vacuity Witnesses

This module complements `Papers.arxiv_2409_06315.Presentation` under standard Lean axioms with:

1. **Discrepancy 1 completion**: `not_isFinitelyPresented_c4ErratumKer`, proving that
   `c4ErratumChar.ker` on `(cycleGraph 4, {0, 1, 2})` is not finitely presented even though the
   living subgraph is a tree (hence simply connected) and edge-dominating.
2. **Discrepancy 3 counterexamples**: proof that closed weighted walks telescope identically to `1`
   in `FreeGroup V` (`weightedWalkFG_closed_eq_one`), so `τ(w_s · (closed walk) · w_s⁻¹) = 1`,
   and explicit proof on `(K₂, (1, 2))` that the literal `R₁, R₂, R₃` presentation surjects onto the
   non-abelian free group `FreeGroup Bool` and is therefore not isomorphic to `k2OneTwoChar.ker`.
3. **Joint non-vacuity witnesses**, including a non-complete $5$-vertex graph with a dead-dead
   edge, signed non-unit coprime weights `(-2, 3, 5, 0, 0)`, and a provably non-abelian finitely
   presented kernel.

## Main declarations

* `not_isFinitelyPresented_c4ErratumKer`: Discrepancy 1 non-finite-presentability theorem.
* `weightedEdgeFG`, `weightedWalkFG`, `weightedWalkFG_closed_eq_one`, `literalK2Relators`,
  `not_mulEquiv_literalK2_ker`: Discrepancy 3 counterexamples.
* `k3MixedChar`, `witness_k3_mixed_isFinitelyPresented`, `nonAbelianWitnessGraph`,
  `nonAbelianWitnessChar`, `witness_nonAbelian_signed_isFinitelyPresented`:
  joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2409_06315

open SimpleGraph SimpleGraph.RightAngledArtinGroup

/-! ### 1. Discrepancy 1 Completion and Discrepancy 3 Counterexamples -/

section DiscrepanciesOneAndThree

/-- On `cycleGraph 4` with living set `{0, 1, 2}` and character `c4ErratumChar`
(`0, 1, 2 ↦ 1`, `3 ↦ 0`), `IsZeroDominating`, `IsEdgeDominating`, and simple connectedness of the
living subgraph (`IsRelSimplyConnected`) all hold, yet `c4ErratumChar.ker` is **not** finitely
presented (it is isomorphic to `bestvinaBradySubgroup (cycleGraph 4)` via `c4ErratumKerEquiv`),
confirming that `IsOneDominating` (connectedness of each dead vertex's restricted link) cannot be
weakened to edge-domination. -/
theorem not_isFinitelyPresented_c4ErratumKer :
    ¬ Group.IsFinitelyPresented c4ErratumChar.ker := by
  intro hfp
  have hchar : ((cycleGraph 4).raagLift (fun _ ↦ Multiplicative.ofAdd (1 : ℤ))
      (fun _ ↦ Commute.all _ _)) = canonicalChar (cycleGraph 4) := by
    apply (cycleGraph 4).raag_hom_ext; intro v; simp
  have hbb : Group.IsFinitelyPresented (bestvinaBradySubgroup (cycleGraph 4)) := by
    rw [bestvinaBradySubgroup_def, ← hchar]
    exact Group.IsFinitelyPresented.equiv c4ErratumKerEquiv
  exact not_isFinitelyPresented_bestvinaBradySubgroup_cycleGraph_four hbb

variable {V : Type*}

/-- Free-group weighted edge word `a_u^(m / n_u) * a_v^(-(m / n_v))` in `FreeGroup V`. -/
def weightedEdgeFG (n : V → ℕ) (u v : V) (m : ℤ) : FreeGroup V :=
  (FreeGroup.of u) ^ (m / (n u : ℤ)) * (FreeGroup.of v) ^ (-(m / (n v : ℤ)))

/-- Free-group weighted walk word obtained by multiplying `weightedEdgeFG n u v m` along a walk in
`livingGraph Γ φ`. -/
def weightedWalkFG {Γ : SimpleGraph V} {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ}
    (n : V → ℕ) : ∀ {u v : livingVerts Γ φ}, (livingGraph Γ φ).Walk u v → ℤ → FreeGroup V
  | _, _, .nil, _ => 1
  | u, _, .cons (v := v) _ p, m => weightedEdgeFG n u.1 v.1 m * weightedWalkFG n p m

/-- In `FreeGroup V`, any weighted walk word `weightedWalkFG n p m` telescopes directly to
`weightedEdgeFG n u.1 v.1 m`, so every closed weighted walk `p : u → u` equals `1` identically in
`FreeGroup V` — hence `τ(w_s · C · w_s⁻¹) = 1` identically in `FreeGroup (ℤ × V)` and contributes
zero relations to `R₁`. -/
theorem weightedWalkFG_eq_weightedEdgeFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} (n : V → ℕ) {u v : livingVerts Γ φ}
    (p : (livingGraph Γ φ).Walk u v) (m : ℤ) :
    weightedWalkFG n p m = weightedEdgeFG n u.1 v.1 m := by
  induction p with
  | nil => simp [weightedWalkFG, weightedEdgeFG]
  | @cons u x v _ q ih =>
    rw [weightedWalkFG, ih, weightedEdgeFG, weightedEdgeFG, weightedEdgeFG]
    group

theorem weightedWalkFG_closed_eq_one {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} (n : V → ℕ) {u : livingVerts Γ φ}
    (p : (livingGraph Γ φ).Walk u u) (m : ℤ) :
    weightedWalkFG n p m = 1 := by
  rw [weightedWalkFG_eq_weightedEdgeFG, weightedEdgeFG]
  group

theorem reidemeisterRewriteFG_conj_weightedWalkFG_closed {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} (n : V → ℕ) {ℓ : ℕ} (a : Fin ℓ → V)
    (r : Fin ℓ → ℤ) (s m : ℤ) {u : livingVerts Γ φ} (p : (livingGraph Γ φ).Walk u u) :
    reidemeisterRewriteFG (fun v ↦ (n v : ℤ))
      (transversalFG a r s * weightedWalkFG n p m * (transversalFG a r s)⁻¹) = 1 := by
  rw [weightedWalkFG_closed_eq_one, mul_one, mul_inv_cancel, reidemeisterRewriteFG_one]

/-- Literal `R₁, R₂, R₃` relator set on `K₂` (`⊤ : SimpleGraph (Fin 2)`) with weights `n = ![1, 2]`,
transversal `a = ![0]`, `r = ![1]`, and `N = 2` (`R₃` for all `t : ℤ`, `R₂` restricted to `|s| < 2`,
and `R₁` closed weighted walk rewrites for `|s| < 2`). -/
def literalK2Relators : Set (FreeGroup (ℤ × Fin 2)) :=
  {r | (∃ (t : ℤ) (v : Fin 2),
      r = (FreeGroup.of (t, v))⁻¹ *
        reidemeisterRewriteFG (fun i : Fin 2 ↦ ((![1, 2] i : ℕ) : ℤ))
          (transversalFG (![0] : Fin 1 → Fin 2) (![1] : Fin 1 → ℤ) t *
            FreeGroup.of v *
            (transversalFG (![0] : Fin 1 → Fin 2) (![1] : Fin 1 → ℤ)
              (t + ((![1, 2] v : ℕ) : ℤ)))⁻¹)) ∨
    (∃ (s : ℤ) (u v : Fin 2), s.natAbs < 2 ∧ (⊤ : SimpleGraph (Fin 2)).Adj u v ∧
      r = reidemeisterRewriteFG (fun i : Fin 2 ↦ ((![1, 2] i : ℕ) : ℤ))
        (transversalFG (![0] : Fin 1 → Fin 2) (![1] : Fin 1 → ℤ) s *
          (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) *
          (transversalFG (![0] : Fin 1 → Fin 2) (![1] : Fin 1 → ℤ) s)⁻¹)) ∨
    (∃ (s m : ℤ) (u : livingVerts (⊤ : SimpleGraph (Fin 2)) k2OneTwoChar)
        (p : (livingGraph (⊤ : SimpleGraph (Fin 2)) k2OneTwoChar).Walk u u), s.natAbs < 2 ∧
      r = reidemeisterRewriteFG (fun i : Fin 2 ↦ ((![1, 2] i : ℕ) : ℤ))
        (transversalFG (![0] : Fin 1 → Fin 2) (![1] : Fin 1 → ℤ) s *
          weightedWalkFG ![1, 2] p (2 * m) *
          (transversalFG (![0] : Fin 1 → Fin 2) (![1] : Fin 1 → ℤ) s)⁻¹))}

private lemma mk_zpowWord_eq_zpow {α : Type*} (x : α) (k : ℤ) :
    FreeGroup.mk (zpowWord x k) = (FreeGroup.of x) ^ k := by
  induction k using Int.induction_on with
  | zero =>
    rw [zpowWord_def]; simp [FreeGroup.one_eq_mk]
  | succ k ih =>
    have h1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
    rw [h1, zpowWord_def]
    have hnn : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
    rw [decide_eq_true hnn, Int.natAbs_natCast, List.replicate_succ]
    change FreeGroup.mk ([(x, true)] ++ List.replicate k (x, true)) = _
    rw [← FreeGroup.mul_mk]
    have htail : FreeGroup.mk (List.replicate k (x, true)) = (FreeGroup.of x) ^ (k : ℤ) := by
      have hk : zpowWord x (k : ℤ) = List.replicate k (x, true) := by
        rw [zpowWord_def, decide_eq_true (Int.natCast_nonneg k), Int.natAbs_natCast]
      rw [← hk, ih]
    rw [htail, show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, zpow_add_one]
    change FreeGroup.of x * (FreeGroup.of x) ^ (k : ℤ) = (FreeGroup.of x) ^ (k : ℤ) * FreeGroup.of x
    exact (Commute.zpow_right (Commute.refl _) (k : ℤ)).eq
  | pred k ih =>
    have h1 : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by omega
    rw [h1, zpowWord_def]
    have hneg : ¬ ((0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ)) := by omega
    rw [decide_eq_false hneg, Int.natAbs_neg, Int.natAbs_natCast, List.replicate_succ]
    change FreeGroup.mk ([(x, false)] ++ List.replicate k (x, false)) = _
    rw [← FreeGroup.mul_mk]
    have htail : FreeGroup.mk (List.replicate k (x, false)) = (FreeGroup.of x) ^ (-(k : ℤ)) := by
      cases k with
      | zero => simp [FreeGroup.one_eq_mk]
      | succ m =>
        have hnm : ¬ ((0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ)) := by omega
        have hz : zpowWord x (-((m + 1 : ℕ) : ℤ)) = List.replicate (m + 1) (x, false) := by
          rw [zpowWord_def, decide_eq_false hnm, Int.natAbs_neg, Int.natAbs_natCast]
        rw [← hz, ih]
    have hinv : FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ := by
      simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
    rw [hinv, htail, show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega, zpow_sub_one]
    exact (Commute.zpow_right (Commute.refl (FreeGroup.of x)) (-(k : ℤ))).inv_left.eq

private lemma transversalFG_k2 (m : ℤ) :
    transversalFG (![0] : Fin 1 → Fin 2) (![1] : Fin 1 → ℤ) m = (FreeGroup.of (0 : Fin 2)) ^ m := by
  rw [transversalFG_def, transversalWord_def]
  have hfl : (List.finRange 1).flatMap (fun i ↦ zpowWord ((![0] : Fin 1 → Fin 2) i)
      (m * (![1] : Fin 1 → ℤ) i)) = zpowWord (0 : Fin 2) m := by
    simp [List.finRange]
  rw [hfl, mk_zpowWord_eq_zpow]

/-- On `K₂` with weights `(1, 2)` and transversal `w_m = a_0^m`, `k2OneTwoChar.ker` is abelian,
whereas the literal `R₁, R₂, R₃` presentation `PresentedGroup literalK2Relators` (with `R₁ = {1}`
and `R₂` restricted to `|s| < N = 2`) surjects onto the non-abelian free group `FreeGroup Bool`
and is therefore **not** isomorphic to `k2OneTwoChar.ker`. -/
theorem not_mulEquiv_literalK2_ker :
    IsEmpty (PresentedGroup literalK2Relators ≃* k2OneTwoChar.ker) := by
  let n : Fin 2 → ℤ := fun i ↦ ((![1, 2] i : ℕ) : ℤ)
  let fBool : ℤ × Fin 2 → FreeGroup Bool := fun p ↦
    if p.2 = 0 then 1 else if p.1 ≤ 2 then FreeGroup.of false else FreeGroup.of true
  let ψ : FreeGroup (ℤ × Fin 2) →* FreeGroup Bool := FreeGroup.lift fBool
  have hshift : ∀ (m : ℤ) (w : TauCeti.PresentationWord (Fin 2)),
      (∀ p ∈ w, p.1 = 0) →
      ψ (FreeGroup.mk (TauCeti.Schreier.rewrite (charPerm n) m w)) = 1 := by
    intro m w hw
    induction w generalizing m with
    | nil => simp [← FreeGroup.one_eq_mk]
    | cons hd tl ih =>
      have h0 : hd.1 = 0 := hw hd (List.mem_cons_self ..)
      have htl : ∀ p ∈ tl, p.1 = 0 := fun p hp ↦ hw p (List.mem_cons_of_mem _ hp)
      cases hb : hd.2
      · rw [show hd = (0, false) from Prod.ext h0 hb, TauCeti.Schreier.rewrite_cons_false]
        change ψ (FreeGroup.mk ([(_, false)] ++ _)) = 1
        rw [← FreeGroup.mul_mk, map_mul, ih _ htl, mul_one]
        have hinv : FreeGroup.mk [(((charPerm n 0).symm m, (0 : Fin 2)), false)] =
            (FreeGroup.of ((charPerm n 0).symm m, (0 : Fin 2)))⁻¹ := by
          simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
        rw [hinv, map_inv]; simp [ψ, fBool]
      · rw [show hd = (0, true) from Prod.ext h0 hb, TauCeti.Schreier.rewrite_cons_true]
        change ψ (FreeGroup.mk ([(_, true)] ++ _)) = 1
        rw [← FreeGroup.mul_mk, map_mul, ih _ htl, mul_one]
        change ψ (FreeGroup.of (m, 0)) = 1
        simp [ψ, fBool]
  have htrace0 : ∀ (k : ℤ),
      TauCeti.Schreier.trace (charPerm n) (0 : ℤ) (zpowWord (0 : Fin 2) k) = k := by
    intro k
    have hc : charLift n (FreeGroup.mk (zpowWord (0 : Fin 2) k)) = Multiplicative.ofAdd k := by
      rw [mk_zpowWord_eq_zpow, map_zpow, charLift_of]
      have hn0 : n 0 = 1 := rfl
      rw [hn0, ← ofAdd_zsmul]; simp
    rw [trace_charPerm, hc]; simp
  have hmem0 : ∀ (k : ℤ) (p : Fin 2 × Bool), p ∈ zpowWord (0 : Fin 2) k → p.1 = 0 := by
    intro k p hp; rw [zpowWord_def] at hp
    exact congrArg Prod.fst (List.eq_of_mem_replicate hp)
  have hψ_rw_conj0 : ∀ (s : ℤ) (v : Fin 2),
      ψ (reidemeisterRewriteFG n
          ((FreeGroup.of (0 : Fin 2)) ^ s * FreeGroup.of v *
            ((FreeGroup.of (0 : Fin 2)) ^ (s + n v))⁻¹)) =
        fBool (s, v) := by
    intro s v
    have hword : (FreeGroup.of (0 : Fin 2)) ^ s * FreeGroup.of v *
        ((FreeGroup.of (0 : Fin 2)) ^ (s + n v))⁻¹ =
        FreeGroup.mk (zpowWord 0 s ++ [(v, true)] ++ zpowWord 0 (-(s + n v))) := by
      rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mk_zpowWord_eq_zpow, mk_zpowWord_eq_zpow,
        zpow_neg]
      rfl
    rw [hword, reidemeisterRewriteFG_mk, reidemeisterRewrite_def,
      TauCeti.Schreier.rewrite_append, TauCeti.Schreier.rewrite_append,
      ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul,
      hshift _ _ (hmem0 s), one_mul, htrace0 s,
      TauCeti.Schreier.rewrite_cons_true, TauCeti.Schreier.rewrite_nil,
      hshift _ _ (hmem0 _), mul_one]
    change ψ (FreeGroup.of (s, v)) = fBool (s, v)
    simp [ψ]
  have hψ_kill : ∀ r ∈ literalK2Relators, ψ r = 1 := by
    intro r hr
    rcases hr with ⟨t, v, rfl⟩ | ⟨s, u, v, hs, hadj, rfl⟩ | ⟨s, m, u, p, _, rfl⟩
    · rw [map_mul, map_inv, transversalFG_k2, transversalFG_k2, hψ_rw_conj0 t v]
      simp [ψ]
    · have hcomm_eq : ∀ (x y : Fin 2),
          FreeGroup.of x * FreeGroup.of y * (FreeGroup.of x)⁻¹ * (FreeGroup.of y)⁻¹ ∈
            (charLift n).ker := fun x y ↦ by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, charLift_of,
          charLift_of]
        rw [mul_comm (Multiplicative.ofAdd (n x)) (Multiplicative.ofAdd (n y))]
        group
      have hcalc : ∀ (s : ℤ), s.natAbs < 2 →
          ψ (reidemeisterRewriteFG n
            ((FreeGroup.of (0 : Fin 2)) ^ s *
              (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) *
              ((FreeGroup.of (0 : Fin 2)) ^ s)⁻¹)) = 1 := by
        intro s hs
        have hdecomp :
            (FreeGroup.of (0 : Fin 2)) ^ s *
              (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) *
              ((FreeGroup.of (0 : Fin 2)) ^ s)⁻¹ =
            ((FreeGroup.of (0 : Fin 2)) ^ (s + 1) * FreeGroup.of 1 *
              ((FreeGroup.of (0 : Fin 2)) ^ (s + 1 + n 1))⁻¹) *
            ((FreeGroup.of (0 : Fin 2)) ^ (s + n 1) * FreeGroup.of 0 *
              ((FreeGroup.of (0 : Fin 2)) ^ (s + n 1 + n 0))⁻¹)⁻¹ *
            ((FreeGroup.of (0 : Fin 2)) ^ s * FreeGroup.of 1 *
              ((FreeGroup.of (0 : Fin 2)) ^ (s + n 1))⁻¹)⁻¹ := by
          have hn0 : n 0 = 1 := rfl
          have hn1 : n 1 = 2 := rfl
          rw [hn0, hn1]
          have h1 : (FreeGroup.of (0 : Fin 2)) ^ (s + 1) =
              (FreeGroup.of (0 : Fin 2)) ^ s * FreeGroup.of 0 := zpow_add_one _ s
          have h2 : (FreeGroup.of (0 : Fin 2)) ^ (s + 1 + 2) =
              (FreeGroup.of (0 : Fin 2)) ^ (s + 2) * FreeGroup.of 0 := by
            rw [show s + 1 + 2 = (s + 2) + 1 by omega, zpow_add_one]
          have h3 : (FreeGroup.of (0 : Fin 2)) ^ (s + 2 + 1) =
              (FreeGroup.of (0 : Fin 2)) ^ (s + 2) * FreeGroup.of 0 := zpow_add_one _ (s + 2)
          rw [h1, h2, h3]
          group
        have hk : ∀ (t : ℤ) (w : Fin 2),
            (FreeGroup.of (0 : Fin 2)) ^ t * FreeGroup.of w *
              ((FreeGroup.of (0 : Fin 2)) ^ (t + n w))⁻¹ ∈ (charLift n).ker := fun t w ↦ by
          rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_zpow, map_zpow, charLift_of,
            charLift_of]
          have hn0 : n 0 = 1 := rfl
          rw [hn0, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, ← ofAdd_neg, ← ofAdd_add]
          simp
        rw [hdecomp,
          reidemeisterRewriteFG_mul n (Subgroup.mul_mem _ (hk _ _) (Subgroup.inv_mem _ (hk _ _))),
          reidemeisterRewriteFG_mul n (hk _ _), reidemeisterRewriteFG_inv n (hk _ _),
          reidemeisterRewriteFG_inv n (hk _ _), map_mul, map_mul, map_inv, map_inv,
          hψ_rw_conj0, hψ_rw_conj0, hψ_rw_conj0]
        have hs1 : s + 1 ≤ 2 := by omega
        have hs0 : s ≤ 2 := by omega
        simp [fBool, hs1, hs0]
      rw [transversalFG_k2]
      fin_cases u <;> fin_cases v
      · exact absurd hadj (by decide)
      · exact hcalc s hs
      · have hinv_comm :
            (FreeGroup.of (0 : Fin 2)) ^ s *
              (FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹) *
              ((FreeGroup.of (0 : Fin 2)) ^ s)⁻¹ =
            ((FreeGroup.of (0 : Fin 2)) ^ s *
              (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) *
              ((FreeGroup.of (0 : Fin 2)) ^ s)⁻¹)⁻¹ := by group
        have hker_c :
            (FreeGroup.of (0 : Fin 2)) ^ s *
              (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) *
              ((FreeGroup.of (0 : Fin 2)) ^ s)⁻¹ ∈ (charLift n).ker :=
          (MonoidHom.normal_ker (charLift n)).conj_mem _ (hcomm_eq 0 1) _
        change ψ (reidemeisterRewriteFG n ((FreeGroup.of (0 : Fin 2)) ^ s *
            (FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹) *
            ((FreeGroup.of (0 : Fin 2)) ^ s)⁻¹)) = 1
        rw [hinv_comm, reidemeisterRewriteFG_inv n hker_c, map_inv, hcalc s hs, inv_one]
      · exact absurd hadj (by decide)
    · rw [show (fun i : Fin 2 ↦ ((![1, 2] i : ℕ) : ℤ)) = fun v ↦ ((![1, 2] v : ℕ) : ℤ) from rfl,
        reidemeisterRewriteFG_conj_weightedWalkFG_closed, map_one]
  let qHom : PresentedGroup literalK2Relators →* FreeGroup Bool :=
    PresentedGroup.toGroup (f := fBool) hψ_kill
  refine ⟨fun e ↦ ?_⟩
  have hk2_comm : ∀ x y : k2OneTwoChar.ker, x * y = y * x := fun x y ↦ by
    apply Subtype.ext
    have hcomm_raag : ∀ a b : (⊤ : SimpleGraph (Fin 2)).RightAngledArtinGroup, a * b = b * a := by
      let ab : (⊤ : SimpleGraph (Fin 2)).RightAngledArtinGroup →*
          Multiplicative (Fin 2 →₀ ℤ) := (⊤ : SimpleGraph (Fin 2)).toFinsuppInt
      let invAb : Multiplicative (Fin 2 →₀ ℤ) →* (⊤ : SimpleGraph (Fin 2)).RightAngledArtinGroup :=
        { toFun := fun z ↦
            (⊤ : SimpleGraph (Fin 2)).raagGen 0 ^ (Multiplicative.toAdd z 0) *
              (⊤ : SimpleGraph (Fin 2)).raagGen 1 ^ (Multiplicative.toAdd z 1)
          map_one' := by simp
          map_mul' := fun z₁ z₂ ↦ by
            have hc : Commute ((⊤ : SimpleGraph (Fin 2)).raagGen 0)
                ((⊤ : SimpleGraph (Fin 2)).raagGen 1) :=
              (⊤ : SimpleGraph (Fin 2)).commute_raagGen_of_adj (by decide)
            simp only [toAdd_mul, Finsupp.add_apply, zpow_add]
            have hc' := hc.zpow_zpow (Multiplicative.toAdd z₂ 0) (Multiplicative.toAdd z₁ 1)
            calc (⊤ : SimpleGraph (Fin 2)).raagGen 0 ^ Multiplicative.toAdd z₁ 0 *
                  (⊤ : SimpleGraph (Fin 2)).raagGen 0 ^ Multiplicative.toAdd z₂ 0 *
                  ((⊤ : SimpleGraph (Fin 2)).raagGen 1 ^ Multiplicative.toAdd z₁ 1 *
                    (⊤ : SimpleGraph (Fin 2)).raagGen 1 ^ Multiplicative.toAdd z₂ 1)
                = (⊤ : SimpleGraph (Fin 2)).raagGen 0 ^ Multiplicative.toAdd z₁ 0 *
                    ((⊤ : SimpleGraph (Fin 2)).raagGen 0 ^ Multiplicative.toAdd z₂ 0 *
                      (⊤ : SimpleGraph (Fin 2)).raagGen 1 ^ Multiplicative.toAdd z₁ 1) *
                    (⊤ : SimpleGraph (Fin 2)).raagGen 1 ^ Multiplicative.toAdd z₂ 1 := by group
              _ = _ := by rw [hc'.eq]; group }
      have hleft : invAb.comp ab = MonoidHom.id _ := by
        apply (⊤ : SimpleGraph (Fin 2)).raag_hom_ext; intro v
        fin_cases v <;> simp [invAb, ab]
      intro a b
      calc a * b = invAb (ab (a * b)) := (DFunLike.congr_fun hleft (a * b)).symm
        _ = invAb (ab a * ab b) := by rw [map_mul]
        _ = invAb (ab b * ab a) := by rw [mul_comm (ab a) (ab b)]
        _ = invAb (ab (b * a)) := by rw [← map_mul]
        _ = b * a := DFunLike.congr_fun hleft (b * a)
    exact hcomm_raag x.1 y.1
  let g₁ : PresentedGroup literalK2Relators := PresentedGroup.of (2, 1)
  let g₂ : PresentedGroup literalK2Relators := PresentedGroup.of (3, 1)
  have hcomm_lit : g₁ * g₂ = g₂ * g₁ := by
    apply e.injective
    rw [map_mul, map_mul, hk2_comm]
  have hbool := congrArg qHom hcomm_lit
  simp only [map_mul, qHom, g₁, g₂, PresentedGroup.toGroup.of, fBool] at hbool
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, show (2 : ℤ) ≤ 2 by decide,
    show ¬ ((3 : ℤ) ≤ 2) by decide] at hbool
  have hne : FreeGroup.of false * FreeGroup.of true ≠ FreeGroup.of true * FreeGroup.of false := by
    intro h
    have hred := congrArg FreeGroup.toWord h
    change FreeGroup.reduce [(false, true), (true, true)] =
      FreeGroup.reduce [(true, true), (false, true)] at hred
    have h1 : FreeGroup.reduce [(false, true), (true, true)] = [(false, true), (true, true)] := rfl
    have h2 : FreeGroup.reduce [(true, true), (false, true)] = [(true, true), (false, true)] := rfl
    rw [h1, h2] at hred
    exact absurd (congrArg List.head? hred) (by decide)
  exact hne hbool

end DiscrepanciesOneAndThree

/-! ### 2. Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Mixed living/dead character on `K₃ = ⊤ : SimpleGraph (Fin 3)` sending `0 ↦ 2`, `1 ↦ 3`,
`2 ↦ 0` (coprime positive living weights `2, 3` plus one dead vertex `2`). -/
noncomputable def k3MixedChar :
    (⊤ : SimpleGraph (Fin 3)).RightAngledArtinGroup →* Multiplicative ℤ :=
  (⊤ : SimpleGraph (Fin 3)).raagLift
    (fun i ↦ Multiplicative.ofAdd (![(2 : ℤ), 3, 0] i))
    (fun {_ _} _ ↦ Commute.all _ _)

@[simp] theorem k3MixedChar_raagGen (i : Fin 3) :
    k3MixedChar ((⊤ : SimpleGraph (Fin 3)).raagGen i) =
      Multiplicative.ofAdd (![(2 : ℤ), 3, 0] i) := by
  rw [k3MixedChar]
  exact (⊤ : SimpleGraph (Fin 3)).raagLift_raagGen _ (fun {_ _} _ ↦ Commute.all _ _) i

/-- Joint non-vacuity witness for `isFinitelyPresented_ker` on a genuine mixed living/dead graph
`(K₃, (2, 3, 0))` with non-unit coprime living weights and a dead vertex. -/
theorem witness_k3_mixed_isFinitelyPresented :
    Function.Surjective k3MixedChar ∧
      (∀ v, 0 ≤ vertexWeight (⊤ : SimpleGraph (Fin 3)) k3MixedChar v) ∧
      (livingVerts (⊤ : SimpleGraph (Fin 3)) k3MixedChar).Nonempty ∧
      livingVerts (⊤ : SimpleGraph (Fin 3)) k3MixedChar ≠ Set.univ ∧
      IsOneDominating (⊤ : SimpleGraph (Fin 3))
        (livingVerts (⊤ : SimpleGraph (Fin 3)) k3MixedChar) ∧
      Group.IsFinitelyPresented k3MixedChar.ker := by
  have hsurj : Function.Surjective k3MixedChar := fun y ↦ by
    refine ⟨((⊤ : SimpleGraph (Fin 3)).raagGen 1 * ((⊤ : SimpleGraph (Fin 3)).raagGen 0)⁻¹) ^
      Multiplicative.toAdd y, ?_⟩
    rw [map_zpow, map_mul, map_inv, k3MixedChar_raagGen, k3MixedChar_raagGen]
    change (Multiplicative.ofAdd (3 : ℤ) * (Multiplicative.ofAdd (2 : ℤ))⁻¹) ^
      Multiplicative.toAdd y = y
    rw [← ofAdd_neg, ← ofAdd_add, show (3 : ℤ) + -(2 : ℤ) = 1 by decide, ← ofAdd_zsmul]
    simp
  have hnonneg : ∀ v, 0 ≤ vertexWeight (⊤ : SimpleGraph (Fin 3)) k3MixedChar v := fun v ↦ by
    fin_cases v <;> simp [vertexWeight_def]
  have hmem0 : (0 : Fin 3) ∈ livingVerts (⊤ : SimpleGraph (Fin 3)) k3MixedChar := by
    rw [mem_livingVerts_iff_vertexWeight_ne_zero]; simp [vertexWeight_def]
  have hmem1 : (1 : Fin 3) ∈ livingVerts (⊤ : SimpleGraph (Fin 3)) k3MixedChar := by
    rw [mem_livingVerts_iff_vertexWeight_ne_zero]; simp [vertexWeight_def]
  have hnot2 : (2 : Fin 3) ∉ livingVerts (⊤ : SimpleGraph (Fin 3)) k3MixedChar := by
    rw [mem_livingVerts_iff_vertexWeight_ne_zero]; simp [vertexWeight_def]
  have hne_univ : livingVerts (⊤ : SimpleGraph (Fin 3)) k3MixedChar ≠ Set.univ := fun h ↦
    hnot2 (h ▸ Set.mem_univ (2 : Fin 3))
  have hdom : IsOneDominating (⊤ : SimpleGraph (Fin 3))
      (livingVerts (⊤ : SimpleGraph (Fin 3)) k3MixedChar) := by
    rw [isOneDominating_iff]
    intro v hv
    have hv2 : v = 2 := by
      fin_cases v <;> first | rfl | exact (hv hmem0).elim | exact (hv hmem1).elim
    subst hv2
    refine ⟨?_, fun w _ hw ↦ by
      have hw2 : w = 2 := by
        fin_cases w <;> first | rfl | exact (hw hmem0).elim | exact (hw hmem1).elim
      exact ⟨0, hmem0, by decide, hw2 ▸ (by decide)⟩⟩
    refine @Connected.mk _ _ (fun x y ↦ ?_) ⟨⟨0, hmem0, by decide⟩⟩
    by_cases hxy : x = y
    · subst hxy; exact Reachable.refl _
    · exact ⟨Walk.cons (fun h ↦ hxy (Subtype.ext h)) .nil⟩
  have hsimp : (livingGraph (⊤ : SimpleGraph (Fin 3)) k3MixedChar).IsRelSimplyConnected
      (fun c ↦ c.IsCycle ∧ c.length ≤ 3) := by
    have htop : livingGraph (⊤ : SimpleGraph (Fin 3)) k3MixedChar = ⊤ := by
      ext u v
      simp only [livingGraph_adj, top_adj, ne_eq, Subtype.ext_iff]
    let _ : Nonempty (livingVerts (⊤ : SimpleGraph (Fin 3)) k3MixedChar) := ⟨⟨0, hmem0⟩⟩
    rw [htop]
    exact isRelSimplyConnected_top
  exact ⟨hsurj, hnonneg, ⟨0, hmem0⟩, hne_univ, hdom,
    isFinitelyPresented_ker _ _ hsurj hsimp hdom⟩

private def nonAbelianWitnessAdj (i j : Fin 5) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 0) ||
  (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 3 && j == 4) || (i == 4 && j == 3) ||
  (i == 3 && j == 0) || (i == 0 && j == 3) ||
  (i == 3 && j == 1) || (i == 1 && j == 3) ||
  (i == 4 && j == 1) || (i == 1 && j == 4) ||
  (i == 4 && j == 2) || (i == 2 && j == 4)

/-- Non-complete $5$-vertex graph with living path `0 - 1 - 2`, dead-dead edge `3 - 4`, and cross
edges `(3, 0), (3, 1), (4, 1), (4, 2)`. Its RAAG is non-abelian (`¬ Adj 0 2`, `¬ Adj 2 3`), while
the living subgraph is a tree and `{0, 1, 2}` is $1$-dominating (with dead-dead edge `3 - 4`
sharing living neighbor `1`). -/
def nonAbelianWitnessGraph : SimpleGraph (Fin 5) where
  Adj i j := nonAbelianWitnessAdj i j = true
  symm := ⟨fun i j ↦ by revert i j; decide⟩
  loopless := ⟨fun i ↦ by revert i; decide⟩

/-- Signed non-unit coprime character on `nonAbelianWitnessGraph` sending `0 ↦ -2`, `1 ↦ 3`,
`2 ↦ 5`, `3 ↦ 0`, and `4 ↦ 0`. -/
noncomputable def nonAbelianWitnessChar :
    nonAbelianWitnessGraph.RightAngledArtinGroup →* Multiplicative ℤ :=
  nonAbelianWitnessGraph.raagLift
    (fun i ↦ Multiplicative.ofAdd (![(-2 : ℤ), 3, 5, 0, 0] i))
    (fun {_ _} _ ↦ Commute.all _ _)

@[simp] theorem nonAbelianWitnessChar_raagGen (i : Fin 5) :
    nonAbelianWitnessChar (nonAbelianWitnessGraph.raagGen i) =
      Multiplicative.ofAdd (![(-2 : ℤ), 3, 5, 0, 0] i) := by
  rw [nonAbelianWitnessChar]
  exact nonAbelianWitnessGraph.raagLift_raagGen _ (fun {_ _} _ ↦ Commute.all _ _) i

/-- Joint non-vacuity witness on a non-complete, non-abelian RAAG with mixed signed non-unit
coprime weights `(-2, 3, 5, 0, 0)` and a dead-dead edge `3 - 4`, simultaneously witnessing:
non-completeness, surjectivity, non-commutativity of the kernel, negative living weight,
existence of a dead-dead edge, triangle simple connectedness of `livingGraph`, `IsOneDominating`
and `IsOneAcyclicDominating`, inhabitation of `SlabRetractionFrame`, finite generation, and finite
presentability of `nonAbelianWitnessChar.ker`. -/
theorem witness_nonAbelian_signed_isFinitelyPresented :
    nonAbelianWitnessGraph ≠ ⊤ ∧
      Function.Surjective nonAbelianWitnessChar ∧
      ¬ IsMulCommutative nonAbelianWitnessChar.ker ∧
      vertexWeight nonAbelianWitnessGraph nonAbelianWitnessChar 0 < 0 ∧
      (nonAbelianWitnessGraph.Adj 3 4 ∧
        (3 : Fin 5) ∉ livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar ∧
        (4 : Fin 5) ∉ livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar) ∧
      (livingGraph nonAbelianWitnessGraph nonAbelianWitnessChar).IsRelSimplyConnected
        (fun c ↦ c.IsCycle ∧ c.length ≤ 3) ∧
      IsOneDominating nonAbelianWitnessGraph
        (livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar) ∧
      IsOneAcyclicDominating
        (nonAbelianWitnessGraph.supportedCliqueComplex
          (livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar))
        nonAbelianWitnessGraph.cliqueComplex.toPreAbstractSimplicialComplex ∧
      Nonempty (SlabRetractionFrame nonAbelianWitnessGraph
        (signedFlipChar nonAbelianWitnessGraph nonAbelianWitnessChar)
        (absWeight nonAbelianWitnessGraph nonAbelianWitnessChar)) ∧
      Group.FG nonAbelianWitnessChar.ker ∧
      Group.IsFinitelyPresented nonAbelianWitnessChar.ker := by
  let : DecidableRel nonAbelianWitnessGraph.Adj :=
    fun i j ↦ inferInstanceAs (Decidable (nonAbelianWitnessAdj i j = true))
  have hne_top : nonAbelianWitnessGraph ≠ ⊤ := fun h ↦
    absurd (h.symm ▸ (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 0 2))
      (by decide : ¬ nonAbelianWitnessGraph.Adj 0 2)
  have hsurj : Function.Surjective nonAbelianWitnessChar := fun y ↦ by
    refine ⟨(nonAbelianWitnessGraph.raagGen 1 * nonAbelianWitnessGraph.raagGen 0) ^
      Multiplicative.toAdd y, ?_⟩
    rw [map_zpow, map_mul, nonAbelianWitnessChar_raagGen, nonAbelianWitnessChar_raagGen]
    change (Multiplicative.ofAdd (3 : ℤ) * Multiplicative.ofAdd (-2 : ℤ)) ^
      Multiplicative.toAdd y = y
    rw [← ofAdd_add, show (3 : ℤ) + (-2 : ℤ) = 1 by decide, ← ofAdd_zsmul]
    simp
  have hnoncomm : ¬ IsMulCommutative nonAbelianWitnessChar.ker := by
    intro hcomm
    let toFreeBool : nonAbelianWitnessGraph.RightAngledArtinGroup →* FreeGroup Bool :=
      nonAbelianWitnessGraph.raagLift
        (fun i : Fin 5 ↦ if i = 3 then FreeGroup.of false
          else if i = 2 then FreeGroup.of true else 1)
        (fun {u v} hadj ↦ by
          fin_cases u <;> fin_cases v <;>
            first
            | exact absurd hadj (by decide)
            | simp [Commute, SemiconjBy])
    let x : nonAbelianWitnessChar.ker := ⟨nonAbelianWitnessGraph.raagGen 3, by
      rw [MonoidHom.mem_ker, nonAbelianWitnessChar_raagGen]; rfl⟩
    let y : nonAbelianWitnessChar.ker :=
      ⟨nonAbelianWitnessGraph.raagGen 2 ^ (2 : ℤ) *
          nonAbelianWitnessGraph.raagGen 0 ^ (5 : ℤ), by
        rw [MonoidHom.mem_ker, map_mul, map_zpow, map_zpow, nonAbelianWitnessChar_raagGen,
          nonAbelianWitnessChar_raagGen]
        change Multiplicative.ofAdd (5 : ℤ) ^ (2 : ℤ) *
          Multiplicative.ofAdd (-2 : ℤ) ^ (5 : ℤ) = 1
        rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
        rfl⟩
    have hxy := congrArg (fun g : nonAbelianWitnessChar.ker ↦ toFreeBool g.1)
      (hcomm.is_comm.comm x y)
    have hx : toFreeBool x.1 = FreeGroup.of false := by
      simp [toFreeBool, x]
    have hy : toFreeBool y.1 = FreeGroup.of true * FreeGroup.of true := by
      simp [toFreeBool, y, sq]
    simp only [Subgroup.coe_mul, map_mul, hx, hy] at hxy
    have hred := congrArg FreeGroup.toWord hxy
    change FreeGroup.reduce [(false, true), (true, true), (true, true)] =
      FreeGroup.reduce [(true, true), (true, true), (false, true)] at hred
    have h1 : FreeGroup.reduce [(false, true), (true, true), (true, true)] =
        [(false, true), (true, true), (true, true)] := rfl
    have h2 : FreeGroup.reduce [(true, true), (true, true), (false, true)] =
        [(true, true), (true, true), (false, true)] := rfl
    rw [h1, h2] at hred
    exact absurd (congrArg List.head? hred) (by decide)
  have hmem0 : (0 : Fin 5) ∈ livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar := by
    rw [mem_livingVerts_iff_vertexWeight_ne_zero]; simp [vertexWeight_def]
  have hmem1 : (1 : Fin 5) ∈ livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar := by
    rw [mem_livingVerts_iff_vertexWeight_ne_zero]; simp [vertexWeight_def]
  have hmem2 : (2 : Fin 5) ∈ livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar := by
    rw [mem_livingVerts_iff_vertexWeight_ne_zero]; simp [vertexWeight_def]
  have hnot3 : (3 : Fin 5) ∉ livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar := by
    rw [mem_livingVerts_iff_vertexWeight_ne_zero]; simp [vertexWeight_def]
  have hnot4 : (4 : Fin 5) ∉ livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar := by
    rw [mem_livingVerts_iff_vertexWeight_ne_zero]; simp [vertexWeight_def]
  have htree : (livingGraph nonAbelianWitnessGraph nonAbelianWitnessChar).IsTree := by
    let e : pathGraph 3 ≃g livingGraph nonAbelianWitnessGraph nonAbelianWitnessChar :=
      { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, by
          fin_cases i
          · exact hmem0
          · exact hmem1
          · exact hmem2⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨v.1, by
          fin_cases v
          · simp
          · simp
          · simp
          · exact (hnot3 hv).elim
          · exact (hnot4 hv).elim⟩
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨v, hv⟩ ↦ by
          fin_cases v
          · rfl
          · rfl
          · rfl
          · exact (hnot3 hv).elim
          · exact (hnot4 hv).elim
        map_rel_iff' := fun {i j} ↦ by
          fin_cases i <;> fin_cases j <;>
            (simp only [Equiv.coe_fn_mk, livingGraph_adj, pathGraph_adj]; decide) }
    exact e.isTree_iff.mp (isTree_pathGraph_add_one 2)
  have hsimp : (livingGraph nonAbelianWitnessGraph nonAbelianWitnessChar).IsRelSimplyConnected
      (fun c ↦ c.IsCycle ∧ c.length ≤ 3) :=
    isRelSimplyConnected_of_isTree htree _
  have hdom : IsOneDominating nonAbelianWitnessGraph
      (livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar) := by
    rw [isOneDominating_iff]
    intro v hv
    have hv34 : v = 3 ∨ v = 4 := by
      fin_cases v
      · exact (hv hmem0).elim
      · exact (hv hmem1).elim
      · exact (hv hmem2).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hv34 with rfl | rfl
    · refine ⟨@Connected.mk _ _ (fun x y ↦ ?_) ⟨⟨0, hmem0, by decide⟩⟩, fun w hadj hw ↦ ?_⟩
      · have hx01 : x.1 = 0 ∨ x.1 = 1 := by
          rcases x with ⟨x, hxL, hxA⟩
          fin_cases x
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hxA (by decide)
          · exact (hnot3 hxL).elim
          · exact (hnot4 hxL).elim
        have hy01 : y.1 = 0 ∨ y.1 = 1 := by
          rcases y with ⟨y, hyL, hyA⟩
          fin_cases y
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hyA (by decide)
          · exact (hnot3 hyL).elim
          · exact (hnot4 hyL).elim
        rcases hx01 with hx0 | hx1 <;> rcases hy01 with hy0 | hy1
        · rw [Subtype.ext (hx0.trans hy0.symm)]
        · exact ⟨Walk.cons
            (by change nonAbelianWitnessGraph.Adj x.1 y.1; rw [hx0, hy1]; decide) .nil⟩
        · exact ⟨Walk.cons
            (by change nonAbelianWitnessGraph.Adj x.1 y.1; rw [hx1, hy0]; decide) .nil⟩
        · rw [Subtype.ext (hx1.trans hy1.symm)]
      · have hw4 : w = 4 := by
          fin_cases w
          · exact (hw hmem0).elim
          · exact (hw hmem1).elim
          · exact (hw hmem2).elim
          · exact absurd hadj (by decide)
          · rfl
        exact ⟨1, hmem1, by decide, hw4 ▸ (by decide)⟩
    · refine ⟨@Connected.mk _ _ (fun x y ↦ ?_) ⟨⟨1, hmem1, by decide⟩⟩, fun w hadj hw ↦ ?_⟩
      · have hx12 : x.1 = 1 ∨ x.1 = 2 := by
          rcases x with ⟨x, hxL, hxA⟩
          fin_cases x
          · exact absurd hxA (by decide)
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hnot3 hxL).elim
          · exact (hnot4 hxL).elim
        have hy12 : y.1 = 1 ∨ y.1 = 2 := by
          rcases y with ⟨y, hyL, hyA⟩
          fin_cases y
          · exact absurd hyA (by decide)
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hnot3 hyL).elim
          · exact (hnot4 hyL).elim
        rcases hx12 with hx1 | hx2 <;> rcases hy12 with hy1 | hy2
        · rw [Subtype.ext (hx1.trans hy1.symm)]
        · exact ⟨Walk.cons
            (by change nonAbelianWitnessGraph.Adj x.1 y.1; rw [hx1, hy2]; decide) .nil⟩
        · exact ⟨Walk.cons
            (by change nonAbelianWitnessGraph.Adj x.1 y.1; rw [hx2, hy1]; decide) .nil⟩
        · rw [Subtype.ext (hx2.trans hy2.symm)]
      · have hw3 : w = 3 := by
          fin_cases w
          · exact (hw hmem0).elim
          · exact (hw hmem1).elim
          · exact (hw hmem2).elim
          · rfl
          · exact absurd hadj (by decide)
        exact ⟨1, hmem1, by decide, hw3 ▸ (by decide)⟩
  have hdomAcyc : IsOneAcyclicDominating
      (nonAbelianWitnessGraph.supportedCliqueComplex
        (livingVerts nonAbelianWitnessGraph nonAbelianWitnessChar))
      nonAbelianWitnessGraph.cliqueComplex.toPreAbstractSimplicialComplex :=
    isOneAcyclicDominating_cliqueComplex_iff.mpr hdom
  have hframe := exists_slabRetractionFrame_signed nonAbelianWitnessGraph nonAbelianWitnessChar
    hsurj hsimp.connected (isZeroDominating_of_isOneDominating hdom)
  have hfg : Group.FG nonAbelianWitnessChar.ker :=
    (ker_fg_iff_connected_and_isZeroDominating hsurj).mpr
      ⟨hsimp.connected, isZeroDominating_of_isOneDominating hdom⟩
  have hfp : Group.IsFinitelyPresented nonAbelianWitnessChar.ker :=
    isFinitelyPresented_ker _ _ hsurj hsimp hdom
  exact ⟨hne_top, hsurj, hnoncomm, by simp [vertexWeight_def], ⟨by decide, hnot3, hnot4⟩,
    hsimp, hdom, hdomAcyc, hframe, hfg, hfp⟩

end NonVacuityWitnesses

end Papers.arxiv_2409_06315
