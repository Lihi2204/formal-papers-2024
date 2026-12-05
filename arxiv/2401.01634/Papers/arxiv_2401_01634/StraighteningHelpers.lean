module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, León van Eß, "A minimal
   Gr\"obner basis for simple $\mathfrak{sl}_n$- or $\mathfrak{sp}_n$-modules", arXiv:2401.01634
   (v1), https://arxiv.org/abs/2401.01634. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.PowersetCard
public import Papers.arxiv_2401_01634.NegPolyProjection
public import TauCeti.Algebra.Lie.GeneralLinear.ExteriorPower

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Combinatorial Straightening Derivations and Exterior-Power Antichain Pivots

Provides shared infrastructure for both Type $A_n$ ($\mathfrak{sl}_{n+1}$) and Type $C_n$
($\mathfrak{sp}_{2n}$) straightening operators and fundamental-weight linear independence:

1. **Nonnegative `ℕ`-polynomial derivations (`natDeriv`)**: tracks monomial supports and strictly
   positive diagonal multiplicities without sign-cancellation overhead by lifting through
   `MvPolynomial.map (Nat.castRingHom K)` up to a global sign `ε ^ r`.
2. **Leading-monomial extraction (`degRevLex_of_natPoly_dominates`)**: deduces
   `degRevLex.degree P = s` over any characteristic-zero field `K` from minimal-good-order
   comparisons on `Q.support`.
3. **Exterior-power matrix-unit transitions and antichain pivots**: computes the action of
   off-diagonal matrix units `Matrix.single v u 1` on `exteriorPower.basisWedge`, proves
   uniqueness of product-order antichains from their swapped index sets, and establishes linear
   independence from sum-of-squares triangularity on `Module.Basis.exteriorPower`.

## Source correspondence

* Sections 2.1–2.2 and Section 3 of `arXiv:2401.01634v1`, verified under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_01634

open MvPolynomial (monomial)
open scoped Matrix MonomialOrder

/-! ### Part 1: Nonnegative Combinatorial Polynomial Derivations -/

section NatDeriv

variable {PosRoot : Type*}

/-- Single-step nonnegative derivation on `MvPolynomial PosRoot ℕ` sending `X α` to
`w α • X (next α)`. -/
noncomputable def natDeriv (w : PosRoot → ℕ) (next : PosRoot → PosRoot) :
    Derivation ℕ (MvPolynomial PosRoot ℕ) (MvPolynomial PosRoot ℕ) :=
  MvPolynomial.mkDerivation ℕ fun α ↦ w α • MvPolynomial.X (next α)

@[simp] theorem natDeriv_X (w : PosRoot → ℕ) (next : PosRoot → PosRoot) (α : PosRoot) :
    natDeriv w next (MvPolynomial.X α) = w α • MvPolynomial.X (next α) := by
  simp [natDeriv]

/-- Explicit expansion of `natDeriv` on a monomial `monomial t r`. -/
theorem natDeriv_monomial (w : PosRoot → ℕ) (next : PosRoot → PosRoot)
    (t : PosRoot →₀ ℕ) (r : ℕ) :
    natDeriv w next (monomial t r) =
      ∑ α ∈ t.support,
        monomial (t - Finsupp.single α 1 + Finsupp.single (next α) 1) (r * (t α * w α)) := by
  rw [natDeriv, MvPolynomial.mkDerivation_monomial, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [MvPolynomial.X, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
    MvPolynomial.monomial_mul_monomial, Nat.cast_id]

/-- Support propagation for one step of `natDeriv`. -/
theorem support_natDeriv_subset (w : PosRoot → ℕ) (next : PosRoot → PosRoot)
    {Inv₁ Inv₂ : (PosRoot →₀ ℕ) → Prop} {Q : MvPolynomial PosRoot ℕ}
    (hQ : ∀ t ∈ Q.support, Inv₁ t)
    (hstep : ∀ t, Inv₁ t → ∀ α ∈ t.support, w α ≠ 0 →
      Inv₂ (t - Finsupp.single α 1 + Finsupp.single (next α) 1)) :
    ∀ t' ∈ (natDeriv w next Q).support, Inv₂ t' := by
  classical
  intro t' ht'
  conv at ht' => rw [MvPolynomial.as_sum Q, map_sum]
  obtain ⟨t, htQ, ht't⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ht')
  rw [natDeriv_monomial] at ht't
  obtain ⟨α, hαt, ht'm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ht't)
  have hcoeff : Q.coeff t * (t α * w α) ≠ 0 := fun h0 ↦ by
    rw [h0, MvPolynomial.monomial_zero, MvPolynomial.support_zero] at ht'm
    exact Finset.notMem_empty _ ht'm
  have hw_ne : w α ≠ 0 := fun hw0 ↦ by simp [hw0] at hcoeff
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht'm)]
  exact hstep t (hQ t htQ) α hαt hw_ne

/-- Iterated step-indexed support propagation for `(natDeriv w next)^[r]`. -/
theorem support_iterate_natDeriv (w : PosRoot → ℕ) (next : PosRoot → PosRoot)
    (Inv : ℕ → (PosRoot →₀ ℕ) → Prop) {Q : MvPolynomial PosRoot ℕ}
    (hQ : ∀ t ∈ Q.support, Inv 0 t)
    (hstep : ∀ m t, Inv m t → ∀ α ∈ t.support, w α ≠ 0 →
      Inv (m + 1) (t - Finsupp.single α 1 + Finsupp.single (next α) 1))
    (r : ℕ) :
    ∀ t' ∈ ((natDeriv w next)^[r] Q).support, Inv r t' := by
  induction r with
  | zero => exact hQ
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact support_natDeriv_subset w next ih (hstep m)

/-- Strict positivity of a chosen transition in `natDeriv w next Q`. -/
theorem mem_support_natDeriv_of_pos (w : PosRoot → ℕ) (next : PosRoot → PosRoot)
    {Q : MvPolynomial PosRoot ℕ} {t : PosRoot →₀ ℕ} (ht : t ∈ Q.support)
    {α : PosRoot} (hα : 0 < t α) (hw : 0 < w α) :
    t - Finsupp.single α 1 + Finsupp.single (next α) 1 ∈ (natDeriv w next Q).support := by
  classical
  let t' := t - Finsupp.single α 1 + Finsupp.single (next α) 1
  rw [MvPolynomial.mem_support_iff]
  have hQ_pos : 0 < Q.coeff t := Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.mp ht)
  have hα_mem : α ∈ t.support := Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hα)
  have hle : Q.coeff t * (t α * w α) ≤ (natDeriv w next Q).coeff t' := by
    conv_rhs => rw [MvPolynomial.as_sum Q, map_sum]
    rw [MvPolynomial.coeff_sum]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ht)
    rw [natDeriv_monomial, MvPolynomial.coeff_sum]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hα_mem)
    simp [t', MvPolynomial.coeff_monomial]
  exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.mul_pos hQ_pos (Nat.mul_pos hα hw)) hle)

/-- Iterated positivity: applying `natDeriv w next` `k` times along `α` (`next α ≠ α`, `k ≤ t α`,
`0 < w α`) produces `t - k • single α 1 + k • single (next α) 1` in the support. -/
theorem mem_support_iterate_natDeriv_of_le (w : PosRoot → ℕ) (next : PosRoot → PosRoot)
    {Q : MvPolynomial PosRoot ℕ} {t : PosRoot →₀ ℕ} (ht : t ∈ Q.support)
    {α : PosRoot} (hne : next α ≠ α) (hw : 0 < w α) {k : ℕ} (hk : k ≤ t α) :
    t - k • Finsupp.single α 1 + k • Finsupp.single (next α) 1 ∈
      ((natDeriv w next)^[k] Q).support := by
  classical
  induction k with
  | zero => simpa using ht
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hm_le : m ≤ t α := Nat.le_of_succ_le hk
    have hmem_m := ih hm_le
    let tm := t - m • Finsupp.single α 1 + m • Finsupp.single (next α) 1
    have htm_α : 0 < tm α := by
      simp only [tm, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.smul_single, smul_eq_mul,
        mul_one, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, add_zero]
      omega
    have hstep := mem_support_natDeriv_of_pos w next hmem_m htm_α hw
    have heq : tm - Finsupp.single α 1 + Finsupp.single (next α) 1 =
        t - (m + 1) • Finsupp.single α 1 + (m + 1) • Finsupp.single (next α) 1 := by
      ext β
      simp only [tm, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.smul_single, smul_eq_mul,
        mul_one]
      by_cases hβα : β = α
      · subst hβα
        simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, add_zero]
        omega
      · by_cases hβn : β = next α
        · subst hβn
          simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, tsub_zero]
          omega
        · simp [Ne.symm hβα, Ne.symm hβn]
    rwa [← heq]

/-- Iterated positivity across a list of distinct active roots `(α, k)` when `next` sends active
roots to distinct inactive roots. -/
theorem mem_support_iterate_natDeriv_list {PosRoot : Type*}
    (w : PosRoot → ℕ) (next : PosRoot → PosRoot)
    {Q : MvPolynomial PosRoot ℕ} {t : PosRoot →₀ ℕ} (ht : t ∈ Q.support)
    (ops : List (PosRoot × ℕ))
    (hnodup : (ops.map Prod.fst).Nodup)
    (hw : ∀ p ∈ ops, 0 < w p.1)
    (hne_self : ∀ p ∈ ops, next p.1 ≠ p.1)
    (hdisj : ∀ p ∈ ops, ∀ q ∈ ops, next p.1 ≠ q.1)
    (hle : ∀ p ∈ ops, p.2 ≤ t p.1) :
    (t - (ops.map fun p ↦ p.2 • Finsupp.single p.1 1).sum +
        (ops.map fun p ↦ p.2 • Finsupp.single (next p.1) 1).sum) ∈
      ((natDeriv w next)^[(ops.map Prod.snd).sum] Q).support := by
  classical
  induction ops generalizing Q t with
  | nil => simpa using ht
  | cons p tl ih =>
    obtain ⟨hnot_tl, hnodup_tl⟩ := List.nodup_cons.mp hnodup
    have hp_mem : p ∈ p :: tl := List.mem_cons_self
    have hstep1 := mem_support_iterate_natDeriv_of_le w next ht
      (hne_self p hp_mem) (hw p hp_mem) (hle p hp_mem)
    let t₁ := t - p.2 • Finsupp.single p.1 1 + p.2 • Finsupp.single (next p.1) 1
    have ht₁_le : ∀ q ∈ tl, q.2 ≤ t₁ q.1 := fun q hq ↦ by
      have hqp : q.1 ≠ p.1 := fun heq ↦ hnot_tl (heq ▸ List.mem_map_of_mem hq)
      have hqn : q.1 ≠ next p.1 :=
        (hdisj p hp_mem q (List.mem_cons_of_mem p hq)).symm
      simp only [t₁, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.smul_single, smul_eq_mul,
        mul_one, Finsupp.single_apply, ite_eq_right (Ne.symm hqp), ite_eq_right (Ne.symm hqn),
        tsub_zero, add_zero]
      exact hle q (List.mem_cons_of_mem p hq)
    have hstep2 := ih (Q := ((natDeriv w next)^[p.2]) Q) (t := t₁) hstep1 hnodup_tl
      (fun q hq ↦ hw q (List.mem_cons_of_mem p hq))
      (fun q hq ↦ hne_self q (List.mem_cons_of_mem p hq))
      (fun q₁ hq₁ q₂ hq₂ ↦ hdisj q₁ (List.mem_cons_of_mem p hq₁) q₂ (List.mem_cons_of_mem p hq₂))
      ht₁_le
    simp only [List.map_cons, List.sum_cons]
    rw [add_comm p.2, Function.iterate_add_apply]
    convert hstep2 using 1
    ext β
    simp only [t₁, Finsupp.add_apply, Finsupp.tsub_apply]
    have hsum_apply : ∀ (f : PosRoot × ℕ → PosRoot →₀ ℕ) (l : List (PosRoot × ℕ)),
        (l.map f).sum β = (l.map fun q ↦ f q β).sum := fun f l ↦ by
      induction l with
      | nil => simp
      | cons a l ihl => simp [ihl]
    rw [hsum_apply, hsum_apply]
    by_cases hβn : β = next p.1
    · subst hβn
      have h0 : ((tl.map fun q ↦ (q.2 • Finsupp.single q.1 (1 : ℕ)) (next p.1)).sum) = 0 :=
        List.sum_eq_zero fun x hx ↦ by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          have hne : q.1 ≠ next p.1 := (hdisj p hp_mem q (List.mem_cons_of_mem p hq)).symm
          simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply,
            ite_eq_right hne]
      rw [h0]
      have hps : p.1 ≠ next p.1 := (hne_self p hp_mem).symm
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same,
        Finsupp.single_apply, ite_eq_right hps]
      omega
    · have hp_n0 : (p.2 • Finsupp.single (next p.1) (1 : ℕ)) β = 0 := by
        simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply,
          ite_eq_right (Ne.symm hβn)]
      rw [hp_n0]
      by_cases hβp : β = p.1
      · subst hβp
        have h0 : ((tl.map fun q ↦ (q.2 • Finsupp.single q.1 (1 : ℕ)) p.1).sum) = 0 :=
          List.sum_eq_zero fun x hx ↦ by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
            have hqp : q.1 ≠ p.1 := fun heq ↦ hnot_tl (heq ▸ List.mem_map_of_mem hq)
            simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply,
              ite_eq_right hqp]
        rw [h0]
        omega
      · have hp0 : (p.2 • Finsupp.single p.1 (1 : ℕ)) β = 0 := by
          simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply,
            ite_eq_right (Ne.symm hβp)]
        rw [hp0]
        omega

/-- Intertwines any `K`-derivation `D₀` with `natDeriv w next` on
`MvPolynomial.map (Nat.castRingHom K) Q` up to a global scalar `ε`. -/
theorem derivation_map_natCast_eq_smul_natDeriv {K : Type*} [Field K]
    (D₀ : Derivation K (MvPolynomial PosRoot K) (MvPolynomial PosRoot K))
    (w : PosRoot → ℕ) (next : PosRoot → PosRoot) (S : Set PosRoot) (ε : K)
    (hX : ∀ α ∈ S, D₀ (MvPolynomial.X α) = ε • ((w α : K) • MvPolynomial.X (next α)))
    {Q : MvPolynomial PosRoot ℕ}
    (hsupp : ∀ t ∈ Q.support, ∀ α ∈ t.support, α ∈ S) :
    D₀ (MvPolynomial.map (Nat.castRingHom K) Q) =
      ε • MvPolynomial.map (Nat.castRingHom K) (natDeriv w next Q) := by
  classical
  have hmon : ∀ (r : ℕ) (t : PosRoot →₀ ℕ), (∀ α ∈ t.support, α ∈ S) →
      D₀ (MvPolynomial.map (Nat.castRingHom K) (monomial t r)) =
        ε • MvPolynomial.map (Nat.castRingHom K) (natDeriv w next (monomial t r)) := by
    intro r t
    induction t using Finsupp.induction with
    | zero =>
      intro _
      rw [MvPolynomial.map_monomial, MvPolynomial.monomial_zero', MvPolynomial.derivation_C,
        natDeriv_monomial, Finsupp.support_zero, Finset.sum_empty, map_zero, smul_zero]
    | single_add α k t' hα_not hk_ne ih =>
      intro htS
      have hαS : α ∈ S := htS α <| Finsupp.mem_support_iff.mpr <| by
        simp [Finsupp.notMem_support_iff.mp hα_not, hk_ne]
      have ht'S : ∀ β ∈ t'.support, β ∈ S := fun β hβ ↦ htS β <| by
        rw [Finsupp.mem_support_iff] at hβ ⊢
        by_cases hβα : β = α
        · subst hβα; exact absurd (Finsupp.mem_support_iff.mpr hβ) hα_not
        · rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hβα), zero_add]
          exact hβ
      have hsplit_nat : monomial (Finsupp.single α k + t') r =
          (MvPolynomial.X α ^ k : MvPolynomial PosRoot ℕ) * monomial t' r := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      have hpow_nat : ∀ m : ℕ,
          D₀ (MvPolynomial.map (Nat.castRingHom K)
              (MvPolynomial.X α ^ m : MvPolynomial PosRoot ℕ)) =
            ε • MvPolynomial.map (Nat.castRingHom K)
              (natDeriv w next (MvPolynomial.X α ^ m : MvPolynomial PosRoot ℕ)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, map_mul, MvPolynomial.map_X, D₀.leibniz, (natDeriv w next).leibniz,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
            map_add, map_mul, map_mul, MvPolynomial.map_X,
            ihm, hX α hαS, natDeriv_X, map_nsmul, MvPolynomial.map_X,
            Nat.cast_smul_eq_nsmul K]
          simp only [Algebra.smul_def]
          ring
      rw [hsplit_nat, map_mul, D₀.leibniz, (natDeriv w next).leibniz,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        map_add, map_mul, map_mul, ih ht'S, hpow_nat k]
      simp only [Algebra.smul_def]
      ring
  conv_lhs => rw [MvPolynomial.as_sum Q, map_sum, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum Q, map_sum, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun t ht ↦ hmon (Q.coeff t) t (hsupp t ht)

/-- Iterated `List.replicate r` intertwining for `D₀` and `(natDeriv w next)^[r]`. -/
theorem foldr_replicate_derivation_map_natCast {K X₀ : Type*} [Field K]
    (D₀ : Derivation K (MvPolynomial PosRoot K) (MvPolynomial PosRoot K))
    (x : X₀) (act : X₀ → MvPolynomial PosRoot K → MvPolynomial PosRoot K)
    (hact : ∀ q, act x q = D₀ q)
    (w : PosRoot → ℕ) (next : PosRoot → PosRoot) (S : Set PosRoot) (ε : K)
    (hX : ∀ α ∈ S, D₀ (MvPolynomial.X α) = ε • ((w α : K) • MvPolynomial.X (next α)))
    (hnext : ∀ α ∈ S, w α ≠ 0 → next α ∈ S)
    (r : ℕ) (c : K) {Q : MvPolynomial PosRoot ℕ}
    (hsupp : ∀ t ∈ Q.support, ∀ α ∈ t.support, α ∈ S) :
    (List.replicate r x).foldr act (c • MvPolynomial.map (Nat.castRingHom K) Q) =
      (c * ε ^ r) • MvPolynomial.map (Nat.castRingHom K) (((natDeriv w next)^[r]) Q) := by
  classical
  have hS_iter : ∀ m : ℕ, ∀ t ∈ ((natDeriv w next)^[m] Q).support, ∀ α ∈ t.support, α ∈ S :=
    support_iterate_natDeriv w next (fun _ t ↦ ∀ α ∈ t.support, α ∈ S) hsupp
      fun _ t ht α hα hw ↦ fun β hβ ↦ by
        by_cases hβn : β = next α
        · exact hβn ▸ hnext α (ht α hα) hw
        · refine ht β (Finsupp.mem_support_iff.mpr fun h0 ↦ Finsupp.mem_support_iff.mp hβ ?_)
          simp [Finsupp.single_apply, Ne.symm hβn, h0]
  induction r with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.foldr_cons, ih, hact, D₀.map_smul,
      derivation_map_natCast_eq_smul_natDeriv D₀ w next S ε hX (hS_iter m),
      Function.iterate_succ_apply', smul_smul, pow_succ, mul_assoc]

end NatDeriv

/-! ### Part 2: Leading Monomial Extraction from `MvPolynomial PosRoot ℕ` -/

section LeadingExtraction

/-- Extracts the `lo`-minimal root where two distinct multi-exponents `t ≠ s` differ. -/
theorem exists_min_goodOrder_diff {PosRoot : Type*} [Finite PosRoot]
    (lo : LinearOrder PosRoot) {t s : PosRoot →₀ ℕ} (hne : t ≠ s) :
    ∃ β₀ : PosRoot, t β₀ ≠ s β₀ ∧ ∀ β : PosRoot, lo.lt β β₀ → t β = s β := by
  let _ := Fintype.ofFinite PosRoot
  let _ : LinearOrder PosRoot := lo
  have hne_set : (Finset.univ.filter fun β : PosRoot ↦ t β ≠ s β).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne; ext β
    by_contra hβ
    exact Finset.notMem_empty β (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ β, hβ⟩)
  let β₀ := (Finset.univ.filter fun β : PosRoot ↦ t β ≠ s β).min' hne_set
  refine ⟨β₀, (Finset.mem_filter.mp (Finset.min'_mem _ hne_set)).2, fun β hlt ↦ ?_⟩
  by_contra hβ
  exact not_le_of_gt hlt (Finset.min'_le _ β (Finset.mem_filter.mpr ⟨Finset.mem_univ β, hβ⟩))

/-- Deduces `P ≠ 0` and `degRevLex.degree P = s` (under `dualPosRootLinearOrder lo`) for
`P = c • MvPolynomial.map (Nat.castRingHom K) Q` when `c ≠ 0`, `s ∈ Q.support`, all `t ∈ Q.support`
have equal degree, and `s` is exceeded by `t` at the `lo`-minimal differing root. -/
theorem degRevLex_of_natPoly_dominates {K PosRoot : Type*} [Field K] [CharZero K]
    [Finite PosRoot] [DecidableEq PosRoot] (lo : LinearOrder PosRoot)
    {P : MvPolynomial PosRoot K} {Q : MvPolynomial PosRoot ℕ} {c : K} {s : PosRoot →₀ ℕ}
    (hP : P = c • MvPolynomial.map (Nat.castRingHom K) Q)
    (hc : c ≠ 0) (hs : s ∈ Q.support)
    (hdeg : ∀ t ∈ Q.support, t.degree = s.degree)
    (hdom : ∀ t ∈ Q.support, ∀ β₀ : PosRoot,
      t β₀ ≠ s β₀ → (∀ β : PosRoot, lo.lt β β₀ → t β = s β) → s β₀ < t β₀) :
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder lo
    let _ : WellFoundedGT PosRoot := Finite.to_wellFoundedGT
    P ≠ 0 ∧ TauCeti.MonomialOrder.degRevLex.degree P = s := by
  intro _ _
  let _ := Fintype.ofFinite PosRoot
  set mo := TauCeti.MonomialOrder.degRevLex (σ := PosRoot)
  have hPs_coeff : P.coeff s ≠ 0 := by
    rw [hP, MvPolynomial.coeff_smul, MvPolynomial.coeff_map, smul_eq_mul]
    exact mul_ne_zero hc (Nat.cast_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hs))
  have hs_P : s ∈ P.support := MvPolynomial.mem_support_iff.mpr hPs_coeff
  have hP_ne : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨s, hs_P⟩
  refine ⟨hP_ne, mo.toSyn.injective (le_antisymm ?_ (mo.le_degree hs_P))⟩
  have hdeg_mem : mo.degree P ∈ P.support := mo.degree_mem_support hP_ne
  have hdeg_Q : mo.degree P ∈ Q.support := by
    rw [MvPolynomial.mem_support_iff] at hdeg_mem ⊢
    intro h0; apply hdeg_mem
    have hcoeff : P.coeff (mo.degree P) = c * (Nat.castRingHom K (Q.coeff (mo.degree P))) := by
      rw [← MvPolynomial.coeff_map, ← smul_eq_mul, ← MvPolynomial.coeff_smul, ← hP]
    rw [hcoeff, h0, map_zero, mul_zero]
  set t := mo.degree P
  by_cases hts : t = s
  · exact le_of_eq (congrArg mo.toSyn hts)
  · obtain ⟨β₀, hne_β₀, hmin_β₀⟩ := exists_min_goodOrder_diff lo hts
    have hlt_β₀ := hdom t hdeg_Q β₀ hne_β₀ hmin_β₀
    exact le_of_lt ((degRevLex_lt_of_min_goodOrder_diff (n := 0) lo (hdeg t hdeg_Q)
      hmin_β₀ hlt_β₀).1)

end LeadingExtraction

/-! ### Part 3: Exterior-Power Matrix-Unit Transitions & Antichain Pivots -/

section ExteriorPowerHelpers

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] exteriorPower.glLieRingModule exteriorPower.glLieModule

/-- Replacing `u ∈ S` by `v ∉ S` preserves cardinality. -/
theorem card_insert_erase_of_mem_of_notMem {α : Type*} [DecidableEq α]
    {S : Finset α} {d : ℕ} (hS : S.card = d) {u v : α} (hu : u ∈ S) (hv : v ∉ S) :
    (insert v (S.erase u)).card = d := by
  have hv' : v ∉ S.erase u := fun h ↦ hv (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hv', Finset.card_erase_of_mem hu,
    Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨u, hu⟩), hS]

/-- An off-diagonal matrix unit `Matrix.single v u 1` annihilates `basisWedge K S hS` whenever
`u ∉ S`. -/
theorem lie_single_basisWedge_eq_zero_of_notMem {K : Type*} [CommRing K]
    {m d : ℕ} (S : Finset (Fin m)) (hS : S.card = d) {u v : Fin m} (hu : u ∉ S) :
    ⁅Matrix.single v u (1 : K), exteriorPower.basisWedge K S hS⁆ = 0 := by
  rw [exteriorPower.basisWedge_eq_ιMulti, exteriorPower.gl_lie_def,
    exteriorPower.glLieMap_apply_ιMulti]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hne : S.orderEmbOfFin hS r ≠ u := fun heq ↦ hu (heq ▸ Finset.orderEmbOfFin_mem S hS r)
  have hzero : Matrix.single v u (1 : K) *ᵥ Pi.single (S.orderEmbOfFin hS r) 1 = 0 := by
    rw [Matrix.single_mulVec_eq, Pi.single_eq_of_ne hne.symm, mul_zero, zero_smul]
  rw [hzero, (exteriorPower.ιMulti K d).map_update_zero]

/-- When `u ∈ S` and `v ∉ S`, `Matrix.single v u 1` maps `basisWedge K S hS` to a nonzero `±1`
multiple of `basisWedge K (insert v (S.erase u)) _`. -/
theorem exists_smul_lie_single_basisWedge_of_mem_of_notMem {K : Type*} [Field K]
    {m d : ℕ} (S : Finset (Fin m)) (hS : S.card = d) {u v : Fin m}
    (hu : u ∈ S) (hv : v ∉ S) :
    ∃ c : K, c ≠ 0 ∧
      ⁅Matrix.single v u (1 : K), exteriorPower.basisWedge K S hS⁆ =
        c • exteriorPower.basisWedge K (insert v (S.erase u))
          (card_insert_erase_of_mem_of_notMem hS hu hv) := by
  let S' := insert v (S.erase u)
  have hS' : S'.card = d := card_insert_erase_of_mem_of_notMem hS hu hv
  obtain ⟨r₀, hr₀⟩ := (S.range_orderEmbOfFin hS).ge (Finset.mem_coe.mpr hu)
  let f : Fin d → Fin m := Function.update (⇑(S.orderEmbOfFin hS)) r₀ v
  have hf_mem : ∀ r : Fin d, f r ∈ S' := fun r ↦ by
    by_cases hr : r = r₀
    · subst hr
      simp [f, S']
    · simp only [f, Function.update_of_ne hr, S', Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨fun heq ↦ hr ((S.orderEmbOfFin hS).injective (heq.trans hr₀.symm)),
        Finset.orderEmbOfFin_mem S hS r⟩
  have hf_inj : Function.Injective f := fun r₁ r₂ heq ↦ by
    by_cases h₁ : r₁ = r₀ <;> by_cases h₂ : r₂ = r₀
    · exact h₁.trans h₂.symm
    · subst h₁
      simp only [f, Function.update_self, Function.update_of_ne h₂] at heq
      exact absurd (heq ▸ Finset.orderEmbOfFin_mem S hS r₂) hv
    · subst h₂
      simp only [f, Function.update_self, Function.update_of_ne h₁] at heq
      exact absurd (heq.symm ▸ Finset.orderEmbOfFin_mem S hS r₁) hv
    · simp only [f, Function.update_of_ne h₁, Function.update_of_ne h₂] at heq
      exact (S.orderEmbOfFin hS).injective heq
  let fSub : Fin d → S' := fun r ↦ ⟨f r, hf_mem r⟩
  have hfSub_inj : Function.Injective fSub := fun r₁ r₂ h ↦ hf_inj (congrArg Subtype.val h)
  have hfSub_bij : Function.Bijective fSub :=
    (Fintype.bijective_iff_injective_and_card fSub).mpr
      ⟨hfSub_inj, by rw [Fintype.card_fin, Fintype.card_coe, hS']⟩
  let gIso : Fin d ≃ S' := (S'.orderIsoOfFin hS').toEquiv
  let σ : Equiv.Perm (Fin d) := (Equiv.ofBijective fSub hfSub_bij).trans gIso.symm
  have hfg : ∀ r : Fin d, S'.orderEmbOfFin hS' (σ r) = f r := fun r ↦ by
    have h1 : gIso (σ r) = fSub r := gIso.apply_symm_apply (fSub r)
    exact (Finset.coe_orderIsoOfFin_apply S' hS' (σ r)).symm.trans (congrArg Subtype.val h1)
  let c : K := ((Equiv.Perm.sign σ : ℤ) : K)
  have hc_ne : c ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
    · simp [c, h1]
    · simp [c, hm1]
  refine ⟨c, hc_ne, ?_⟩
  rw [exteriorPower.basisWedge_eq_ιMulti, exteriorPower.gl_lie_def,
    exteriorPower.glLieMap_apply_ιMulti, Finset.sum_eq_single r₀
      (fun r _ hr ↦ by
        have hne : S.orderEmbOfFin hS r ≠ u := fun heq ↦
          hr ((S.orderEmbOfFin hS).injective (heq.trans hr₀.symm))
        rw [Matrix.single_mulVec_eq, Pi.single_eq_of_ne hne.symm, mul_zero, zero_smul,
          (exteriorPower.ιMulti K d).map_update_zero])
      (fun h ↦ absurd (Finset.mem_univ r₀) h)]
  rw [hr₀, Matrix.single_mulVec_eq, Pi.single_eq_same, mul_one, one_smul]
  have hupd : Function.update (fun q ↦ Pi.single (S.orderEmbOfFin hS q) (1 : K)) r₀
      (Pi.single v 1) = (fun q ↦ Pi.single (S'.orderEmbOfFin hS' q) (1 : K)) ∘ σ := by
    funext q
    simp only [Function.comp_apply, hfg q, f, Function.update_apply]
    split_ifs <;> rfl
  rw [hupd, exteriorPower.basisWedge_eq_ιMulti]
  have hperm := congrArg
    (fun F : AlternatingMap K (Fin m → K) (⋀[K]^d (Fin m → K)) (Fin d) ↦
      F (fun q : Fin d ↦ Pi.single (S'.orderEmbOfFin hS' q) (1 : K)))
    ((exteriorPower.ιMulti K d).domDomCongr_perm σ)
  simpa only [AlternatingMap.domDomCongr_apply, smul_apply, Units.smul_def,
    ← Int.cast_smul_eq_zsmul K, c] using hperm

/-- Swaps out `A.image Prod.fst` from `S₀` and inserts `A.image Prod.snd`. -/
def antichainSwapSet {m : ℕ} (S₀ : Finset (Fin m)) (A : Finset (Fin m × Fin m)) :
    Finset (Fin m) :=
  (S₀ \ A.image Prod.fst) ∪ A.image Prod.snd

/-- Cardinality of `antichainSwapSet S₀ A` when `A ⊆ S₀ × S₀ᶜ` has injective projections. -/
theorem card_antichainSwapSet {m : ℕ} (S₀ : Finset (Fin m)) (A : Finset (Fin m × Fin m))
    (hfst : ∀ p ∈ A, p.1 ∈ S₀) (hsnd : ∀ p ∈ A, p.2 ∉ S₀)
    (hinj₁ : ∀ p ∈ A, ∀ q ∈ A, p.1 = q.1 → p = q)
    (hinj₂ : ∀ p ∈ A, ∀ q ∈ A, p.2 = q.2 → p = q) :
    (antichainSwapSet S₀ A).card = S₀.card := by
  have hsub : A.image Prod.fst ⊆ S₀ := fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx; exact hfst p hp
  have hdisj : Disjoint (S₀ \ A.image Prod.fst) (A.image Prod.snd) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx₂
      exact hsnd p hp (Finset.mem_sdiff.mp hx₁).1
  have hc₁ : (A.image Prod.fst).card = A.card := Finset.card_image_of_injOn hinj₁
  have hc₂ : (A.image Prod.snd).card = A.card := Finset.card_image_of_injOn hinj₂
  have hle : A.card ≤ S₀.card := hc₁ ▸ Finset.card_le_card hsub
  rw [antichainSwapSet, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hsub,
    hc₁, hc₂, Nat.sub_add_cancel hle]

private theorem antichain_proj_inj {m : ℕ} {A : Finset (Fin m × Fin m)}
    (hanti : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2)) :
    (∀ p ∈ A, ∀ q ∈ A, p.1 = q.1 → p = q) ∧
      (∀ p ∈ A, ∀ q ∈ A, p.2 = q.2 → p = q) := by
  refine ⟨fun p hp q hq h1 ↦ ?_, fun p hp q hq h2 ↦ ?_⟩
  · by_contra hne
    rcases le_total p.2 q.2 with hle | hle
    · exact hanti p hp q hq hne ⟨h1.le, hle⟩
    · exact hanti q hq p hp (Ne.symm hne) ⟨h1.symm.le, hle⟩
  · by_contra hne
    rcases le_total p.1 q.1 with hle | hle
    · exact hanti p hp q hq hne ⟨hle, h2.le⟩
    · exact hanti q hq p hp (Ne.symm hne) ⟨hle, h2.symm.le⟩

private theorem antichain_eq_of_images_eq {m : ℕ} :
    ∀ (k : ℕ) {A₁ A₂ : Finset (Fin m × Fin m)},
      A₁.card = k →
      (∀ p ∈ A₁, ∀ q ∈ A₁, p ≠ q → ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2)) →
      (∀ p ∈ A₂, ∀ q ∈ A₂, p ≠ q → ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2)) →
      A₁.image Prod.fst = A₂.image Prod.fst →
      A₁.image Prod.snd = A₂.image Prod.snd →
      A₁ = A₂
  | 0, A₁, A₂, hk, _, _, hU, _ => by
    have h1 : A₁ = ∅ := Finset.card_eq_zero.mp hk
    subst h1
    rw [Finset.image_empty] at hU
    exact (Finset.image_eq_empty.mp hU.symm).symm
  | k + 1, A₁, A₂, hk, hanti₁, hanti₂, hU, hV => by
    have hne₁ : A₁.Nonempty := Finset.card_pos.mp (by omega)
    let U := A₁.image Prod.fst
    let V := A₁.image Prod.snd
    have hUne : U.Nonempty := hne₁.image Prod.fst
    have hVne : V.Nonempty := hne₁.image Prod.snd
    let u₀ := U.min' hUne
    let v₀ := V.max' hVne
    have hmem_pair : ∀ {A : Finset (Fin m × Fin m)},
        (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2)) →
        A.image Prod.fst = U → A.image Prod.snd = V → (u₀, v₀) ∈ A := by
      intro A hanti hAU hAV
      have hu₀_mem : u₀ ∈ A.image Prod.fst := by rw [hAU]; exact Finset.min'_mem U hUne
      obtain ⟨p, hpA, hp1⟩ := Finset.mem_image.mp hu₀_mem
      have hp2_ge : ∀ y ∈ V, y ≤ p.2 := fun y hy ↦ by
        have hy_mem : y ∈ A.image Prod.snd := by rwa [hAV]
        obtain ⟨q, hqA, rfl⟩ := Finset.mem_image.mp hy_mem
        by_cases hqp : q = p
        · exact hqp ▸ le_rfl
        · have hq1_mem : q.1 ∈ U := by rw [← hAU]; exact Finset.mem_image_of_mem Prod.fst hqA
          have hu_le : p.1 ≤ q.1 := by rw [hp1]; exact Finset.min'_le U q.1 hq1_mem
          have hnot := hanti p hpA q hqA (Ne.symm hqp)
          exact le_of_lt (lt_of_not_ge fun hle ↦ hnot ⟨hu_le, hle⟩)
      have hp2_mem : p.2 ∈ V := by rw [← hAV]; exact Finset.mem_image_of_mem Prod.snd hpA
      have hp2 : p.2 = v₀ := le_antisymm
        (Finset.le_max' V p.2 hp2_mem)
        (hp2_ge v₀ (Finset.max'_mem V hVne))
      have hp_eq : p = (u₀, v₀) := Prod.ext hp1 hp2
      exact hp_eq ▸ hpA
    have hp₁ : (u₀, v₀) ∈ A₁ := hmem_pair hanti₁ rfl rfl
    have hp₂ : (u₀, v₀) ∈ A₂ := hmem_pair hanti₂ hU.symm hV.symm
    have herase_img : ∀ {A : Finset (Fin m × Fin m)},
        (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2)) →
        (u₀, v₀) ∈ A → A.image Prod.fst = U → A.image Prod.snd = V →
        (A.erase (u₀, v₀)).image Prod.fst = U.erase u₀ ∧
          (A.erase (u₀, v₀)).image Prod.snd = V.erase v₀ := by
      intro A hanti hp hAU hAV
      have ⟨hinj1, hinj2⟩ := antichain_proj_inj hanti
      refine ⟨?_, ?_⟩
      · ext x; simp only [Finset.mem_image, Finset.mem_erase]
        refine ⟨fun ⟨q, ⟨hqne, hqA⟩, hqx⟩ ↦
            ⟨fun hxu ↦ hqne (hinj1 q hqA (u₀, v₀) hp (hqx.trans hxu)),
              by rw [← hAU]; exact hqx ▸ Finset.mem_image_of_mem Prod.fst hqA⟩,
          fun ⟨hxne, hxU⟩ ↦ ?_⟩
        have hxA : x ∈ A.image Prod.fst := by rwa [hAU]
        obtain ⟨q, hqA, rfl⟩ := Finset.mem_image.mp hxA
        exact ⟨q, ⟨fun hqe ↦ hxne (congrArg Prod.fst hqe), hqA⟩, rfl⟩
      · ext y; simp only [Finset.mem_image, Finset.mem_erase]
        refine ⟨fun ⟨q, ⟨hqne, hqA⟩, hqy⟩ ↦
            ⟨fun hyv ↦ hqne (hinj2 q hqA (u₀, v₀) hp (hqy.trans hyv)),
              by rw [← hAV]; exact hqy ▸ Finset.mem_image_of_mem Prod.snd hqA⟩,
          fun ⟨hyne, hyV⟩ ↦ ?_⟩
        have hyA : y ∈ A.image Prod.snd := by rwa [hAV]
        obtain ⟨q, hqA, rfl⟩ := Finset.mem_image.mp hyA
        exact ⟨q, ⟨fun hqe ↦ hyne (congrArg Prod.snd hqe), hqA⟩, rfl⟩
    obtain ⟨hU₁, hV₁⟩ := herase_img hanti₁ hp₁ rfl rfl
    obtain ⟨hU₂, hV₂⟩ := herase_img hanti₂ hp₂ hU.symm hV.symm
    have hcard' : (A₁.erase (u₀, v₀)).card = k := by
      rw [Finset.card_erase_of_mem hp₁]; omega
    have heq_erase := antichain_eq_of_images_eq k hcard'
      (fun p hp q hq ↦ hanti₁ p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq))
      (fun p hp q hq ↦ hanti₂ p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq))
      (hU₁.trans hU₂.symm) (hV₁.trans hV₂.symm)
    rw [← Finset.insert_erase hp₁, ← Finset.insert_erase hp₂, heq_erase]

/-- Two product-order antichains `A₁, A₂ ⊆ S₀ × S₀ᶜ` with equal `antichainSwapSet` are equal. -/
theorem antichain_eq_of_antichainSwapSet_eq {m : ℕ} {S₀ : Finset (Fin m)}
    {A₁ A₂ : Finset (Fin m × Fin m)}
    (hfst₁ : ∀ p ∈ A₁, p.1 ∈ S₀) (hsnd₁ : ∀ p ∈ A₁, p.2 ∉ S₀)
    (hanti₁ : ∀ p ∈ A₁, ∀ q ∈ A₁, p ≠ q → ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2))
    (hfst₂ : ∀ p ∈ A₂, p.1 ∈ S₀) (hsnd₂ : ∀ p ∈ A₂, p.2 ∉ S₀)
    (hanti₂ : ∀ p ∈ A₂, ∀ q ∈ A₂, p ≠ q → ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2))
    (heq : antichainSwapSet S₀ A₁ = antichainSwapSet S₀ A₂) :
    A₁ = A₂ := by
  have hrec : ∀ {A : Finset (Fin m × Fin m)},
      (∀ p ∈ A, p.1 ∈ S₀) → (∀ p ∈ A, p.2 ∉ S₀) →
      S₀ \ antichainSwapSet S₀ A = A.image Prod.fst ∧
        antichainSwapSet S₀ A \ S₀ = A.image Prod.snd := by
    intro A hfst hsnd
    refine ⟨?_, ?_⟩
    · ext x
      simp only [antichainSwapSet, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, not_or,
        not_and, not_not]
      constructor
      · rintro ⟨hxS, h1, _⟩; exact h1 hxS
      · rintro ⟨p, hp, rfl⟩
        refine ⟨hfst p hp, fun _ ↦ ⟨p, hp, rfl⟩, ?_⟩
        rintro ⟨q, hq, hqp⟩
        exact hsnd q hq (hqp ▸ hfst p hp)
    · ext y
      simp only [antichainSwapSet, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨h, hyS⟩; exact h.elim (fun ⟨hS, _⟩ ↦ absurd hS hyS) id
      · rintro ⟨p, hp, rfl⟩
        exact ⟨Or.inr ⟨p, hp, rfl⟩, hsnd p hp⟩
  obtain ⟨hU₁, hV₁⟩ := hrec hfst₁ hsnd₁
  obtain ⟨hU₂, hV₂⟩ := hrec hfst₂ hsnd₂
  exact antichain_eq_of_images_eq A₁.card rfl hanti₁ hanti₂
    (hU₁.symm.trans (by rw [heq, hU₂])) (hV₁.symm.trans (by rw [heq, hV₂]))

/-- Sum-of-squares score $\Phi(S) = \sum_{x \in S} (x : \mathbb{Z})^2$ on `Finset (Fin m)`. -/
def finsetSqScore {m : ℕ} (S : Finset (Fin m)) : ℤ :=
  ∑ x ∈ S, ((x : ℕ) : ℤ) ^ 2

/-- Change in `finsetSqScore` upon replacing `u ∈ S` by `v ∉ S`. -/
theorem finsetSqScore_insert_erase {m : ℕ} {S : Finset (Fin m)} {u v : Fin m}
    (hu : u ∈ S) (hv : v ∉ S) :
    finsetSqScore (insert v (S.erase u)) =
      finsetSqScore S + ((v : ℕ) : ℤ) ^ 2 - ((u : ℕ) : ℤ) ^ 2 := by
  have hv' : v ∉ S.erase u := fun h ↦ hv (Finset.mem_of_mem_erase h)
  unfold finsetSqScore
  rw [Finset.sum_insert hv', ← Finset.sum_erase_add S (f := fun x : Fin m ↦ ((x : ℕ) : ℤ) ^ 2) hu]
  ring

/-- Deduces `LinearIndependent K vec` on `⋀[K]^d (Fin m → K)` from injective `basisWedge` pivots
`T : ι → Set.powersetCard (Fin m) d` whose non-pivot terms have strictly larger `finsetSqScore`. -/
theorem linearIndependent_exteriorPower_of_sqScore_pivots {K ι : Type*} [Field K]
    {m d : ℕ} (vec : ι → ⋀[K]^d (Fin m → K))
    (T : ι → Set.powersetCard (Fin m) d) (hT_inj : Function.Injective T)
    (hpivot_ne : ∀ i : ι, ((Pi.basisFun K (Fin m)).exteriorPower d).repr (vec i) (T i) ≠ 0)
    (hscore : ∀ i : ι, ∀ S ∈ (((Pi.basisFun K (Fin m)).exteriorPower d).repr (vec i)).support,
      S = T i ∨ finsetSqScore (T i).1 < finsetSqScore S.1) :
    LinearIndependent K vec := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i₀ hi₀
  by_contra hci₀
  let supp := s.filter fun i ↦ c i ≠ 0
  have hne : supp.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hci₀⟩⟩
  obtain ⟨i_min, hi_min_mem, hi_min_le⟩ :=
    Finset.exists_min_image supp (fun i ↦ finsetSqScore (T i).1) hne
  obtain ⟨hi_min_s, hci_min⟩ := Finset.mem_filter.mp hi_min_mem
  set B := (Pi.basisFun K (Fin m)).exteriorPower d
  have hcoord := DFunLike.congr_fun (congrArg B.repr hc) (T i_min)
  rw [map_sum, map_zero, Finsupp.zero_apply, Finset.sum_apply'] at hcoord
  have hsingle : ∑ i ∈ s, (B.repr (c i • vec i)) (T i_min) =
      c i_min * (B.repr (vec i_min)) (T i_min) := by
    rw [Finset.sum_eq_single i_min (fun i his hne_i ↦ ?_) (fun h ↦ absurd hi_min_s h)]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      by_cases hci : c i = 0
      · simp [hci]
      · suffices (B.repr (vec i)) (T i_min) = 0 by simp [this]
        by_contra hne_r
        rcases hscore i (T i_min) (Finsupp.mem_support_iff.mpr hne_r) with heq | hlt
        · exact hne_i (hT_inj heq.symm)
        · exact not_le_of_gt hlt (hi_min_le i (Finset.mem_filter.mpr ⟨his, hci⟩))
  rw [hsingle] at hcoord
  exact mul_ne_zero hci_min (hpivot_ne i_min) hcoord

/-- Evaluates the enveloping-algebra action of a `{0, 1}`-valued PBW monomial
`D.negBasis.pbwBasis s` on a module vector `w` as an iterated `List.foldr` along
`s.support.sort (· ≤ ·)`. -/
theorem representation_map_incl_pbwBasis_of_le_one
    {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
    {b : (LieAlgebra.IsKilling.rootSystem H).Base} {PosRoot : Type*} [Fintype PosRoot]
    [DecidableEq PosRoot] {n : ℕ} (D : TriangularLieData K L H b PosRoot n) [LinearOrder PosRoot]
    {W : Type*} [AddCommGroup W] [Module K W] [LieRingModule L W] [LieModule K L W]
    (w : W) {s : PosRoot →₀ ℕ} (hs : ∀ α, s α ≤ 1) :
    TauCeti.UniversalEnvelopingAlgebra.representation K L W
        (TauCeti.UniversalEnvelopingAlgebra.map K (TauCeti.negativeNilradical H b).incl
          (D.negBasis.pbwBasis s)) w =
      (s.support.sort (· ≤ ·)).foldr (fun α v ↦ ⁅D.rootVecF α, v⁆) w := by
  let φ := (TauCeti.UniversalEnvelopingAlgebra.representation K L W).comp
    (TauCeti.UniversalEnvelopingAlgebra.map K (TauCeti.negativeNilradical H b).incl)
  change φ (D.negBasis.pbwBasis s) w = _
  rw [D.negBasis.pbwBasis_eq_prod_pow s]
  have hmap_eq : (s.support.sort (· ≤ ·)).map
      (fun α ↦ _root_.UniversalEnvelopingAlgebra.ι K (D.negBasis α) ^ s α) =
      (s.support.sort (· ≤ ·)).map
        (fun α ↦ _root_.UniversalEnvelopingAlgebra.ι K (D.negBasis α)) :=
    List.map_congr_left fun α hα ↦ by
      have hne : s α ≠ 0 := Finsupp.mem_support_iff.mp ((Finset.mem_sort _).mp hα)
      have hle := hs α
      have h1 : s α = 1 := by omega
      rw [h1, pow_one]
  rw [hmap_eq]
  induction (s.support.sort (· ≤ ·)) with
  | nil => simp [φ]
  | cons α tl ih =>
    rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ih, List.foldr_cons]
    dsimp only [φ]
    rw [AlgHom.comp_apply, TauCeti.UniversalEnvelopingAlgebra.map_ι,
      TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply, LieSubalgebra.coe_incl,
      D.coe_negBasis_apply]

/-- Verifies `TauCeti.IsHighestWeightVector b lam w` on the basis elements `D.simpleCoroot i` of `H`
and `D.rootVecE α` of `positiveNilradical H b`. -/
theorem isHighestWeightVector_of_simpleCoroot_and_rootVecE
    {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
    {b : (LieAlgebra.IsKilling.rootSystem H).Base} {PosRoot : Type*} [Fintype PosRoot]
    [DecidableEq PosRoot] {n : ℕ} (D : TriangularLieData K L H b PosRoot n)
    {W : Type*} [AddCommGroup W] [Module K W] [LieRingModule L W] [LieModule K L W]
    {lam : Module.Dual K H} {w : W} (hw_ne : w ≠ 0)
    (hcartan : ∀ i : Fin n, ⁅(D.simpleCoroot i : L), w⁆ = lam (D.simpleCoroot i) • w)
    (hpos : ∀ α : PosRoot, ⁅D.rootVecE α, w⁆ = 0) :
    TauCeti.IsHighestWeightVector b lam w := by
  refine TauCeti.isHighestWeightVector_iff.mpr ⟨hw_ne, fun h ↦ ?_, fun x hx ↦ ?_⟩
  · change ⁅H.incl h, w⁆ = lam h • w
    conv_lhs => rw [← D.cartanBasis.sum_repr h, map_sum, sum_lie]
    conv_rhs => rw [← D.cartanBasis.sum_repr h, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, LieSubalgebra.coe_incl, D.cartanBasis_apply, smul_lie, hcartan i, map_smul,
      smul_eq_mul, mul_smul]
  · let y : TauCeti.positiveNilradical H b := ⟨x, hx⟩
    change ⁅(TauCeti.positiveNilradical H b).incl y, w⁆ = 0
    rw [← D.posBasis.sum_repr y, map_sum, sum_lie]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [map_smul, LieSubalgebra.coe_incl, D.coe_posBasis_apply, smul_lie, hpos α, smul_zero]

/-- Inserting a swap `(u, v) ∈ S₀ × S₀ᶜ` with fresh `u` and `v` updates `antichainSwapSet` by
erasing `u` and inserting `v`. -/
theorem antichainSwapSet_insert {m : ℕ} {S₀ : Finset (Fin m)} {A : Finset (Fin m × Fin m)}
    {u v : Fin m} (hsnd : ∀ p ∈ A, p.2 ∉ S₀)
    (hu : u ∈ S₀) (hv : v ∉ S₀)
    (huA : u ∉ A.image Prod.fst) (hvA : v ∉ A.image Prod.snd) :
    u ∈ antichainSwapSet S₀ A ∧ v ∉ antichainSwapSet S₀ A ∧
      insert v ((antichainSwapSet S₀ A).erase u) = antichainSwapSet S₀ (insert (u, v) A) := by
  have hu_mem : u ∈ antichainSwapSet S₀ A :=
    Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, huA⟩)
  have hv_not : v ∉ antichainSwapSet S₀ A := fun h ↦ by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hv (Finset.mem_sdiff.mp h1).1
    · exact hvA h2
  refine ⟨hu_mem, hv_not, ?_⟩
  ext x
  simp only [antichainSwapSet, Finset.image_insert, Finset.mem_insert, Finset.mem_erase,
    Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (rfl | ⟨hxu, ⟨hxS, hx1⟩ | hx2⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨hxS, fun h ↦ h.elim hxu hx1⟩
    · exact Or.inr (Or.inr hx2)
  · rintro (⟨hxS, hx_not⟩ | rfl | hx2)
    · exact Or.inr ⟨fun hxu ↦ hx_not (Or.inl hxu),
        Or.inl ⟨hxS, fun hx1 ↦ hx_not (Or.inr hx1)⟩⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨fun hxu ↦ ?_, Or.inr hx2⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx2
      exact hsnd p hp (hxu ▸ hu)

/-- Constructs an element of `Set.powersetCard (Fin m) d` from `S.card = d`. -/
def mkPowersetCard {m d : ℕ} (S : Finset (Fin m)) (hS : S.card = d) :
    Set.powersetCard (Fin m) d :=
  ⟨S, hS⟩

private theorem card_of_powersetCard {m d : ℕ} (Z : Set.powersetCard (Fin m) d) : Z.1.card = d :=
  Z.2

@[simp] theorem coe_mkPowersetCard {m d : ℕ} (S : Finset (Fin m)) (hS : S.card = d) :
    (mkPowersetCard S hS).1 = S :=
  id rfl

private theorem repr_lie_single_basisWedge_cases {K : Type*} [Field K] {m d : ℕ}
    (S : Set.powersetCard (Fin m) d) {p q : Fin m} (hqp : q ≠ p) :
    let B := (Pi.basisFun K (Fin m)).exteriorPower d
    (p ∈ S.1 ∧ q ∉ S.1 ∧
      ∃ (c : K) (hp : p ∈ S.1) (hq : q ∉ S.1),
        c ≠ 0 ∧ ⁅Matrix.single q p (1 : K), B S⁆ =
          c • B (mkPowersetCard (insert q (S.1.erase p))
            (card_insert_erase_of_mem_of_notMem (card_of_powersetCard S) hp hq))) ∨
      ⁅Matrix.single q p (1 : K), B S⁆ = 0 := by
  intro B
  have hBS : ∀ Z : Set.powersetCard (Fin m) d,
      B Z = exteriorPower.basisWedge K Z.1 (card_of_powersetCard Z) := fun Z ↦ by
    dsimp only [B]
    rw [exteriorPower.basis_apply]
    exact (exteriorPower.basisWedge_eq_ιMulti_family Z.1 (card_of_powersetCard Z)).symm
  by_cases hp : p ∈ S.1
  · by_cases hq : q ∈ S.1
    · right
      rw [hBS S]
      exact exteriorPower.lie_single_basisWedge_eq_zero_of_ne_of_mem_imp_mem
        S.1 (card_of_powersetCard S) hqp fun _ ↦ hq
    · left
      obtain ⟨c, hc, heq⟩ :=
        exists_smul_lie_single_basisWedge_of_mem_of_notMem (K := K)
          S.1 (card_of_powersetCard S) hp hq
      let Z' := mkPowersetCard (insert q (S.1.erase p))
        (card_insert_erase_of_mem_of_notMem (card_of_powersetCard S) hp hq)
      exact ⟨hp, hq, c, hp, hq, hc, by rw [hBS S, heq]; exact congrArg (c • ·) (hBS Z').symm⟩
  · right
    rw [hBS S]
    exact lie_single_basisWedge_eq_zero_of_notMem S.1 (card_of_powersetCard S) hp

private theorem step_lie_sqScore_pivot {K : Type*} [Field K] {m d : ℕ}
    {x : ⋀[K]^d (Fin m → K)} {T₀ : Set.powersetCard (Fin m) d}
    (hpivot₀ : ((Pi.basisFun K (Fin m)).exteriorPower d).repr x T₀ ≠ 0)
    (hscore₀ : ∀ S ∈ (((Pi.basisFun K (Fin m)).exteriorPower d).repr x).support,
      S = T₀ ∨ finsetSqScore T₀.1 < finsetSqScore S.1)
    {M : Matrix (Fin m) (Fin m) K} {u v : Fin m}
    (hu : u ∈ T₀.1) (hv : v ∉ T₀.1)
    (hM : ∃ (c₁ c₂ : K) (u' v' : Fin m), c₁ ≠ 0 ∧
      M = c₁ • Matrix.single v u 1 + c₂ • Matrix.single v' u' 1 ∧
      (c₂ = 0 ∨ (v' ≠ u' ∧ ((v : ℕ) : ℤ) ^ 2 - ((u : ℕ) : ℤ) ^ 2 <
        ((v' : ℕ) : ℤ) ^ 2 - ((u' : ℕ) : ℤ) ^ 2))) :
    let B := (Pi.basisFun K (Fin m)).exteriorPower d
    let T₁ : Set.powersetCard (Fin m) d :=
      mkPowersetCard (insert v (T₀.1.erase u))
        (card_insert_erase_of_mem_of_notMem (card_of_powersetCard T₀) hu hv)
    B.repr ⁅M, x⁆ T₁ ≠ 0 ∧
      ∀ S' ∈ (B.repr ⁅M, x⁆).support, S' = T₁ ∨ finsetSqScore T₁.1 < finsetSqScore S'.1 := by
  classical
  intro B T₁
  obtain ⟨c₁, c₂, u', v', hc₁, rfl, hc₂⟩ := hM
  have hvu : v ≠ u := fun h ↦ hv (h ▸ hu)
  have hT₁_score : finsetSqScore T₁.1 =
      finsetSqScore T₀.1 + ((v : ℕ) : ℤ) ^ 2 - ((u : ℕ) : ℤ) ^ 2 :=
    finsetSqScore_insert_erase hu hv
  have hunit_supp : ∀ {p q : Fin m} (hqp : q ≠ p) {S' : Set.powersetCard (Fin m) d},
      (B.repr ⁅Matrix.single q p (1 : K), x⁆) S' ≠ 0 →
      ∃ S ∈ (B.repr x).support, ∃ (hp : p ∈ S.1) (hq : q ∉ S.1),
        S' = mkPowersetCard (insert q (S.1.erase p))
          (card_insert_erase_of_mem_of_notMem (card_of_powersetCard S) hp hq) := by
    intro p q hqp S' hne
    conv_lhs at hne =>
      rw [← B.sum_repr x, lie_sum, map_sum, Finset.sum_apply']
    obtain ⟨S, _, hS_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul] at hS_ne
    have hS_mem : S ∈ (B.repr x).support :=
      Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hS_ne)
    have hbr_ne : (B.repr ⁅Matrix.single q p (1 : K), B S⁆) S' ≠ 0 := right_ne_zero_of_mul hS_ne
    rcases repr_lie_single_basisWedge_cases (K := K) S hqp with
      ⟨_, _, c, hp, hq, _, heq⟩ | hzero
    · dsimp only [B] at hbr_ne
      rw [heq, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
        Finsupp.single_apply] at hbr_ne
      set Z := mkPowersetCard (insert q (S.1.erase p))
        (card_insert_erase_of_mem_of_notMem (card_of_powersetCard S) hp hq)
      by_cases hSS' : Z = S'
      · exact ⟨S, hS_mem, hp, hq, hSS'.symm⟩
      · simp [hSS'] at hbr_ne
    · dsimp only [B] at hbr_ne
      rw [hzero, map_zero, Finsupp.zero_apply] at hbr_ne
      exact absurd rfl hbr_ne
  have hsec_T₁ : (B.repr (c₂ • ⁅Matrix.single v' u' (1 : K), x⁆)) T₁ = 0 := by
    rcases hc₂ with rfl | ⟨hv'u', hlt_sq⟩
    · simp
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      suffices (B.repr ⁅Matrix.single v' u' (1 : K), x⁆) T₁ = 0 by simp [this]
      by_contra hne
      obtain ⟨S, hS_mem, hp, hq, hT₁_eq⟩ := hunit_supp hv'u' hne
      have hsc_eq := congrArg (fun Z : Set.powersetCard (Fin m) d ↦ finsetSqScore Z.1) hT₁_eq
      dsimp only [T₁] at hsc_eq
      rw [coe_mkPowersetCard, coe_mkPowersetCard, finsetSqScore_insert_erase hu hv,
        finsetSqScore_insert_erase hp hq] at hsc_eq
      have hS_ge : finsetSqScore T₀.1 ≤ finsetSqScore S.1 := by
        rcases hscore₀ S hS_mem with rfl | hlt
        · exact le_rfl
        · exact hlt.le
      omega
  have hprim_T₁ : (B.repr ⁅Matrix.single v u (1 : K), x⁆) T₁ ≠ 0 := by
    conv_lhs => rw [← B.sum_repr x, lie_sum, map_sum, Finset.sum_apply']
    rw [Finset.sum_eq_single T₀
      (fun S _ hST₀ ↦ by
        rw [lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
        by_cases hSx0 : B.repr x S = 0
        · simp [hSx0]
        · have hS_mem : S ∈ (B.repr x).support := Finsupp.mem_support_iff.mpr hSx0
          suffices (B.repr ⁅Matrix.single v u (1 : K), B S⁆) T₁ = 0 by simp [this]
          rcases repr_lie_single_basisWedge_cases (K := K) S hvu with
            ⟨_, _, c, hp, hq, _, heq⟩ | hzero
          · dsimp only [B]
            rw [heq, map_smul, Module.Basis.repr_self, Finsupp.smul_single, Finsupp.single_apply]
            have hne_T₁ : mkPowersetCard (insert v (S.1.erase u))
                (card_insert_erase_of_mem_of_notMem (card_of_powersetCard S) hp hq) ≠ T₁ := by
              intro heq'
              have hsc := congrArg (fun Z : Set.powersetCard (Fin m) d ↦ finsetSqScore Z.1) heq'
              dsimp only [T₁] at hsc
              rw [coe_mkPowersetCard, coe_mkPowersetCard, finsetSqScore_insert_erase hp hq,
                finsetSqScore_insert_erase hu hv] at hsc
              have hlt := (hscore₀ S hS_mem).resolve_left hST₀
              omega
            simp [hne_T₁]
          · dsimp only [B]
            rw [hzero, map_zero, Finsupp.zero_apply])
      (fun h ↦ absurd (Finset.mem_univ T₀) h)]
    obtain ⟨c, hc_ne, heq⟩ :=
      exists_smul_lie_single_basisWedge_of_mem_of_notMem (K := K)
        T₀.1 (card_of_powersetCard T₀) hu hv
    have hBT₀ : B T₀ = exteriorPower.basisWedge K T₀.1 (card_of_powersetCard T₀) := by
      dsimp only [B]; rw [exteriorPower.basis_apply]
      exact (exteriorPower.basisWedge_eq_ιMulti_family T₀.1 (card_of_powersetCard T₀)).symm
    have hBT₁ : B T₁ = exteriorPower.basisWedge K (insert v (T₀.1.erase u))
        (card_insert_erase_of_mem_of_notMem (card_of_powersetCard T₀) hu hv) := by
      dsimp only [B, T₁]; rw [exteriorPower.basis_apply]
      exact (exteriorPower.basisWedge_eq_ιMulti_family _ _).symm
    rw [lie_smul, hBT₀, heq, ← hBT₁, map_smul, map_smul, B.repr_self, Finsupp.smul_apply,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one]
    exact mul_ne_zero hpivot₀ hc_ne
  refine ⟨?_, fun S' hS' ↦ ?_⟩
  · rw [add_lie, smul_lie, smul_lie, map_add, Finsupp.add_apply, hsec_T₁, add_zero, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
    exact mul_ne_zero hc₁ hprim_T₁
  · rw [add_lie, smul_lie, smul_lie, map_add, Finsupp.mem_support_iff, Finsupp.add_apply] at hS'
    by_cases h1 : (B.repr (c₁ • ⁅Matrix.single v u (1 : K), x⁆)) S' ≠ 0
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
      obtain ⟨S, hS_mem, hp, hq, rfl⟩ := hunit_supp hvu (right_ne_zero_of_mul h1)
      rcases hscore₀ S hS_mem with rfl | hlt
      · exact Or.inl (Subtype.ext rfl)
      · right
        change finsetSqScore T₁.1 < finsetSqScore (insert v (S.1.erase u))
        rw [finsetSqScore_insert_erase hp hq, hT₁_score]
        omega
    · push Not at h1
      rw [h1, zero_add] at hS'
      rcases hc₂ with rfl | ⟨hv'u', hlt_sq⟩
      · simp at hS'
      · rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hS'
        obtain ⟨S, hS_mem, hp, hq, rfl⟩ := hunit_supp hv'u' (right_ne_zero_of_mul hS')
        right
        change finsetSqScore T₁.1 < finsetSqScore (insert v' (S.1.erase u'))
        rw [finsetSqScore_insert_erase hp hq, hT₁_score]
        have hS_ge : finsetSqScore T₀.1 ≤ finsetSqScore S.1 := by
          rcases hscore₀ S hS_mem with rfl | hlt
          · exact le_rfl
          · exact hlt.le
        omega

/-- Iterated `List.foldr` propagation of the sum-of-squares pivot invariant along a `Nodup` list
of swaps `(u α, v α) ∈ S₀ × S₀ᶜ` with injective projections. -/
theorem foldr_lie_sqScore_pivot {K ι : Type*} [Field K] {m d : ℕ}
    (S₀ : Finset (Fin m)) (hS₀ : S₀.card = d)
    (u v : ι → Fin m) (M : ι → Matrix (Fin m) (Fin m) K)
    (l : List ι) (hl : l.Nodup)
    (hu_mem : ∀ α ∈ l, u α ∈ S₀) (hv_not : ∀ α ∈ l, v α ∉ S₀)
    (hu_inj : ∀ α ∈ l, ∀ β ∈ l, u α = u β → α = β)
    (hv_inj : ∀ α ∈ l, ∀ β ∈ l, v α = v β → α = β)
    (hM : ∀ α ∈ l, ∃ (c₁ c₂ : K) (u' v' : Fin m), c₁ ≠ 0 ∧
      M α = c₁ • Matrix.single (v α) (u α) 1 + c₂ • Matrix.single v' u' 1 ∧
      (c₂ = 0 ∨ (v' ≠ u' ∧ (((v α : ℕ) : ℤ) ^ 2 - ((u α : ℕ) : ℤ) ^ 2 <
        ((v' : ℕ) : ℤ) ^ 2 - ((u' : ℕ) : ℤ) ^ 2)))) :
    let B := (Pi.basisFun K (Fin m)).exteriorPower d
    let x := l.foldr (fun α y ↦ ⁅M α, y⁆) (B (mkPowersetCard S₀ hS₀))
    ∃ T : Set.powersetCard (Fin m) d,
      T.1 = antichainSwapSet S₀ ((l.map fun α ↦ (u α, v α)).toFinset) ∧
      B.repr x T ≠ 0 ∧
      ∀ S' ∈ (B.repr x).support, S' = T ∨ finsetSqScore T.1 < finsetSqScore S'.1 := by
  classical
  intro B
  induction l with
  | nil =>
    refine ⟨mkPowersetCard S₀ hS₀, by simp [antichainSwapSet], ?_, fun S' hS' ↦ Or.inl ?_⟩
    · simp only [List.foldr_nil, B.repr_self, Finsupp.single_eq_same]
      exact one_ne_zero
    · simp only [List.foldr_nil, B.repr_self, Finsupp.mem_support_iff] at hS'
      by_contra hne
      simp [Ne.symm hne] at hS'
  | cons α tl ih =>
    obtain ⟨hα_not_tl, htl_nodup⟩ := List.nodup_cons.mp hl
    have hα_head : α ∈ α :: tl := List.mem_cons_self
    obtain ⟨T₀, hT₀_set, hpivot_tl, hscore_tl⟩ := ih htl_nodup
      (fun β hβ ↦ hu_mem β (List.mem_cons_of_mem α hβ))
      (fun β hβ ↦ hv_not β (List.mem_cons_of_mem α hβ))
      (fun β₁ hβ₁ β₂ hβ₂ ↦ hu_inj β₁ (List.mem_cons_of_mem α hβ₁) β₂ (List.mem_cons_of_mem α hβ₂))
      (fun β₁ hβ₁ β₂ hβ₂ ↦ hv_inj β₁ (List.mem_cons_of_mem α hβ₁) β₂ (List.mem_cons_of_mem α hβ₂))
      (fun β hβ ↦ hM β (List.mem_cons_of_mem α hβ))
    set A₀ := (tl.map fun β ↦ (u β, v β)).toFinset
    have hu_not_A₀ : u α ∉ A₀.image Prod.fst := by
      intro h
      obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp h
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
      exact hα_not_tl (hu_inj α hα_head β (List.mem_cons_of_mem α hβ) hp1.symm ▸ hβ)
    have hv_not_A₀ : v α ∉ A₀.image Prod.snd := by
      intro h
      obtain ⟨p, hp, hp2⟩ := Finset.mem_image.mp h
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
      exact hα_not_tl (hv_inj α hα_head β (List.mem_cons_of_mem α hβ) hp2.symm ▸ hβ)
    have hsnd_A₀ : ∀ p ∈ A₀, p.2 ∉ S₀ := fun p hp ↦ by
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
      exact hv_not β (List.mem_cons_of_mem α hβ)
    obtain ⟨hu_in_T₀, hv_out_T₀, hswap_eq⟩ :=
      antichainSwapSet_insert hsnd_A₀ (hu_mem α hα_head) (hv_not α hα_head) hu_not_A₀ hv_not_A₀
    rw [← hT₀_set] at hu_in_T₀ hv_out_T₀ hswap_eq
    obtain ⟨hpivot₁, hscore₁⟩ :=
      step_lie_sqScore_pivot hpivot_tl hscore_tl hu_in_T₀ hv_out_T₀ (hM α hα_head)
    have hA_cons : ((α :: tl).map fun β ↦ (u β, v β)).toFinset = insert (u α, v α) A₀ := by
      simp [A₀]
    exact ⟨mkPowersetCard (insert (v α) (T₀.1.erase (u α)))
        (card_insert_erase_of_mem_of_notMem (card_of_powersetCard T₀) hu_in_T₀ hv_out_T₀),
      (coe_mkPowersetCard _ _).trans (hswap_eq.trans (congrArg (antichainSwapSet S₀) hA_cons.symm)),
      hpivot₁, hscore₁⟩

end ExteriorPowerHelpers

end Papers.arxiv_2401_01634
