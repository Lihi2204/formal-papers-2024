module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoshi Sogo, "Theory of general theta
   relations, addition formulas, and theta constants identities", arXiv:2412.06076 (v1),
   https://arxiv.org/abs/2412.06076. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06076.Lattices
public import Papers.arxiv_2412_06076.ThetaConstants

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# General Theta Relations and Classical Quartic Identities

This module formalizes the general $n$-fold Riemann theta relation (`general_theta_relation`),
its zero-characteristic specialization (`general_theta_relation_zero_char`), the exact even-$n$
halved formulas (`even_general_theta_relation`, `even_zero_char_theta_relation`), the corrected
odd-$n$ formulas (`odd_general_theta_relation`, `odd_zero_char_theta_relation`), and the classical
genus-$1$ quartic identities of Smith and Jacobi (`smith_quartic_theta_relation_sum`,
`smith_quartic_theta_relation`, `jacobi_quartic_theta_relation_A`,
`jacobi_quartic_theta_identity`) for Kiyoshi Sogo's paper *Theory of general theta relations,
addition formulas, and theta constants identities* (`arXiv:2412.06076v1`).

All definitions and theorems in this module hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_06076.igusaPhi`, `Papers.arxiv_2412_06076.summable_igusaPhi_latticeL`,
  `Papers.arxiv_2412_06076.igusa_lhs_eq_prod_theta`,
  `Papers.arxiv_2412_06076.igusaPhi_reflection_shift`,
  `Papers.arxiv_2412_06076.igusa_rhs_fiber_eq_prod_theta`.
- `Papers.arxiv_2412_06076.general_theta_relation`,
  `Papers.arxiv_2412_06076.general_theta_relation_zero_char`,
  `Papers.arxiv_2412_06076.even_general_theta_relation`,
  `Papers.arxiv_2412_06076.even_zero_char_theta_relation`,
  `Papers.arxiv_2412_06076.odd_general_theta_relation`,
  `Papers.arxiv_2412_06076.odd_zero_char_theta_relation`.
- `Papers.arxiv_2412_06076.smith_quartic_theta_relation_sum`,
  `Papers.arxiv_2412_06076.smith_quartic_theta_relation`,
  `Papers.arxiv_2412_06076.jacobi_quartic_theta_relation_A`,
  `Papers.arxiv_2412_06076.jacobi_quartic_theta_identity`.

## Source correspondence

- `main.tex` (`arXiv:2412.06076v1`):
  Section 1 and
  Section 2.3.

## Formalization Notes

- For odd $n$, `eq. (2.23)` and `eq. (2.24)` carry
  phase coefficient $-n$ on $a' \cdot a''$; using `dualCharOfZMod` on $L / L_1$, the true
  unified coefficient is `dualCharMultiplier n * cycleNumber n - n`, which is $-\lambda(n)$ for
  even $n$ and $n(n - 1)/2$ for odd $n$.
-/

public section

namespace Papers.arxiv_2412_06076

open scoped BigOperators Matrix

/-! ### Igusa's Theta Summand and Absolute Summability on `L` -/

section IgusaSummand

/-- Igusa's `n`-fold theta summand `Φ(ξ)` associated with period matrix `τ`, characteristics
`μ', μ''`, and argument tuple `z` on `(ℚ^g)^n`. -/
noncomputable def igusaPhi {n g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (μ' μ'' z : Fin n → Fin g → ℂ) (ξ : Fin n → Fin g → ℚ) : ℂ :=
  ∏ j : Fin n,
    cexpTwoPiI
      ((1 / 2 : ℂ) * AlgebraicGeometry.quadOmega g τ (fun i ↦ (ξ j i : ℂ) + μ' j i) +
        AlgebraicGeometry.complexDot g (fun i ↦ (ξ j i : ℂ) + μ' j i) (z j + μ'' j))

/-- Unfolding identity for `igusaPhi`. -/
theorem igusaPhi_def {n g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (μ' μ'' z : Fin n → Fin g → ℂ) (ξ : Fin n → Fin g → ℚ) :
    igusaPhi τ μ' μ'' z ξ =
      ∏ j : Fin n,
        cexpTwoPiI
          ((1 / 2 : ℂ) * AlgebraicGeometry.quadOmega g τ (fun i ↦ (ξ j i : ℂ) + μ' j i) +
            AlgebraicGeometry.complexDot g (fun i ↦ (ξ j i : ℂ) + μ' j i) (z j + μ'' j)) := by
  rfl

/-- Pointwise evaluation formula for `igusaPhi`. -/
@[simp, grind =]
lemma igusaPhi_apply {n g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (μ' μ'' z : Fin n → Fin g → ℂ) (ξ : Fin n → Fin g → ℚ) :
    igusaPhi τ μ' μ'' z ξ =
      ∏ j : Fin n,
        cexpTwoPiI
          ((1 / 2 : ℂ) * AlgebraicGeometry.quadOmega g τ (fun i ↦ (ξ j i : ℂ) + μ' j i) +
            AlgebraicGeometry.complexDot g (fun i ↦ (ξ j i : ℂ) + μ' j i) (z j + μ'' j)) := by
  rfl

private theorem summable_norm_thetaCharTerm {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSiegelUpperHalf) (μ' μ'' z : Fin g → ℂ) :
    Summable (fun ξ : Fin g → ℤ ↦
      ‖cexpTwoPiI
        ((1 / 2 : ℂ) * AlgebraicGeometry.quadOmega g τ (fun i ↦ (ξ i : ℂ) + μ' i) +
          AlgebraicGeometry.complexDot g (fun i ↦ (ξ i : ℂ) + μ' i) (z + μ''))‖) := by
  have hsymm : τ.IsSymm := (Matrix.isSiegelUpperHalf_iff.mp hτ).1
  have hbase := AlgebraicGeometry.summable_norm_riemannThetaTerm g hτ (z + μ'' + τ *ᵥ μ')
  let c : ℂ := cexpTwoPiI
    ((1 / 2 : ℂ) * AlgebraicGeometry.quadOmega g τ μ' +
      AlgebraicGeometry.complexDot g μ' (z + μ''))
  refine (hbase.mul_left ‖c‖).congr fun ξ ↦ ?_
  rw [← norm_mul]
  congr 1
  have hadd : (fun i ↦ (ξ i : ℂ) + μ' i) = (fun i ↦ (ξ i : ℂ)) + μ' := rfl
  rw [hadd, AlgebraicGeometry.quadOmega_add g hsymm, AlgebraicGeometry.complexDot_add_left,
    AlgebraicGeometry.bilinOmega_apply]
  simp only [c, cexpTwoPiI_apply, AlgebraicGeometry.riemannThetaTerm_apply, ← Complex.exp_add]
  congr 1
  simp_rw [AlgebraicGeometry.complexDot_add_right]
  ring

private theorem summable_norm_prod_of_summable_norm {g : ℕ} :
    ∀ {n : ℕ} (f : Fin n → (Fin g → ℤ) → ℂ),
      (∀ j : Fin n, Summable (fun ξ : Fin g → ℤ ↦ ‖f j ξ‖)) →
      Summable (fun ξ : Fin n → Fin g → ℤ ↦ ‖∏ j : Fin n, f j (ξ j)‖) ∧
        (∑' ξ : Fin n → Fin g → ℤ, ∏ j : Fin n, f j (ξ j)) =
          ∏ j : Fin n, ∑' ξ : Fin g → ℤ, f j ξ
  | 0, f, _ => ⟨(hasSum_fintype _).summable, by rw [tsum_fintype, Fintype.sum_unique]; simp⟩
  | n + 1, f, hf => by
      have ih := summable_norm_prod_of_summable_norm (fun j : Fin n ↦ f j.succ)
        (fun j ↦ hf j.succ)
      let e := (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin g → ℤ)).symm
      let F : (Fin g → ℤ) × (Fin n → Fin g → ℤ) → ℂ :=
        fun p ↦ f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)
      have hF_eq : ∀ ξ : Fin (n + 1) → Fin g → ℤ,
          (∏ j : Fin (n + 1), f j (ξ j)) = F (e ξ) := fun ξ ↦ by
        rw [Fin.prod_univ_succ]; rfl
      have hnorm_prod : Summable (fun p : (Fin g → ℤ) × (Fin n → Fin g → ℤ) ↦ ‖F p‖) :=
        ((hf 0).mul_of_nonneg ih.1 (fun _ ↦ norm_nonneg _)
          (fun _ ↦ norm_nonneg _)).congr fun p ↦ (norm_mul _ _).symm
      have hnorm_xi :
          Summable (fun ξ : Fin (n + 1) → Fin g → ℤ ↦ ‖∏ j : Fin (n + 1), f j (ξ j)‖) := by
        refine (Equiv.summable_iff e.symm).mp (hnorm_prod.congr fun p ↦ ?_)
        dsimp only [Function.comp_apply]; rw [hF_eq (e.symm p), Equiv.apply_symm_apply]
      refine ⟨hnorm_xi, ?_⟩
      have hsum_F : (∑' ξ : Fin (n + 1) → Fin g → ℤ, ∏ j : Fin (n + 1), f j (ξ j)) =
          ∑' p : (Fin g → ℤ) × (Fin n → Fin g → ℤ), F p := by
        rw [tsum_congr hF_eq]; exact e.tsum_eq F
      rw [hsum_F, Fin.prod_univ_succ, ← ih.2]
      exact (tsum_mul_tsum_of_summable_norm (hf 0) ih.1).symm

private theorem summable_norm_igusaPhi_int {n g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSiegelUpperHalf) (μ' μ'' z : Fin n → Fin g → ℂ) :
    Summable (fun ξ : Fin n → Fin g → ℤ ↦
      ‖igusaPhi τ μ' μ'' z (fun j i ↦ (ξ j i : ℚ))‖) := by
  let f : Fin n → (Fin g → ℤ) → ℂ := fun j ξ_j ↦
    cexpTwoPiI
      ((1 / 2 : ℂ) * AlgebraicGeometry.quadOmega g τ (fun i ↦ (ξ_j i : ℂ) + μ' j i) +
        AlgebraicGeometry.complexDot g (fun i ↦ (ξ_j i : ℂ) + μ' j i) (z j + μ'' j))
  have hf : ∀ j : Fin n, Summable (fun ξ_j : Fin g → ℤ ↦ ‖f j ξ_j‖) :=
    fun j ↦ summable_norm_thetaCharTerm hτ (μ' j) (μ'' j) (z j)
  simpa [igusaPhi_apply, f] using (summable_norm_prod_of_summable_norm f hf).1

/-- Absolute summability of `igusaPhi τ μ' μ'' z` on `latticeL n g` for `NeZero n` and `τ` in
the Siegel upper half-space. -/
theorem summable_igusaPhi_latticeL {n g : ℕ} [NeZero n] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSiegelUpperHalf) (μ' μ'' z : Fin n → Fin g → ℂ) :
    Summable (fun x : latticeL n g ↦ igusaPhi τ μ' μ'' z x.1) := by
  let e := latticeL1ProdEquiv (Nat.pos_of_ne_zero (NeZero.ne n)) (g := g)
  rw [← Equiv.summable_iff e]
  let gProd : (Fin n → Fin g → ℤ) × (Fin g → ZMod (cycleNumber n)) → ℂ :=
    fun p ↦ igusaPhi τ μ' μ'' z (e p).1
  have hfiber : ∀ m' : Fin g → ZMod (cycleNumber n),
      Summable (fun ξ : Fin n → Fin g → ℤ ↦ gProd (ξ, m')) := fun m' ↦ by
    refine (summable_norm_igusaPhi_int hτ
      (fun j i ↦ ratCharVec (cycleNumber n) m' i + μ' j i) μ'' z).of_norm.congr fun ξ ↦ ?_
    simp only [gProd, e, coe_latticeL1ProdEquiv_apply, igusaPhi_apply, Rat.cast_intCast]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    rw [show (fun i ↦ (((fun j' i' ↦ (ξ j' i' : ℚ)) + diagRatCharVec n m') j i : ℂ) + μ' j i) =
        fun i ↦ (ξ j i : ℂ) + (ratCharVec (cycleNumber n) m' i + μ' j i) by
      ext i; simp only [Pi.add_apply, Rat.cast_add, Rat.cast_intCast, cast_diagRatCharVec_apply]
      ring]
  have hsplit : gProd = fun p ↦ ∑ m' : Fin g → ZMod (cycleNumber n),
      if p.2 = m' then gProd (p.1, m') else 0 := by ext p; simp
  change Summable gProd
  rw [hsplit]
  refine summable_sum fun m' _ ↦ ?_
  let ι : (Fin n → Fin g → ℤ) → (Fin n → Fin g → ℤ) × (Fin g → ZMod (cycleNumber n)) :=
    fun ξ ↦ (ξ, m')
  have hι : Function.Injective ι := fun _ _ h ↦ (Prod.mk.inj h).1
  rw [← hι.summable_iff]
  · refine (hfiber m').congr fun ξ ↦ ?_; simp [ι]
  · intro p hp
    simp only [Set.mem_range, not_exists] at hp
    simp [show p.2 ≠ m' from fun h ↦ hp p.1 (Prod.ext rfl h.symm)]

/-- Evaluation of the integer-lattice sum of `igusaPhi` as a product of `n` Riemann theta
functions with characteristics. -/
theorem igusa_lhs_eq_prod_theta {n g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSiegelUpperHalf) (μ' μ'' z : Fin n → Fin g → ℂ) :
    (∑' ξ : Fin n → Fin g → ℤ, igusaPhi τ μ' μ'' z (fun j i ↦ (ξ j i : ℚ))) =
      ∏ j : Fin n,
        AlgebraicGeometry.thetaChar g τ (AlgebraicGeometry.riemannTheta g τ)
          (μ' j) (μ'' j) (z j) := by
  let f : Fin n → (Fin g → ℤ) → ℂ := fun j ξ_j ↦
    cexpTwoPiI
      ((1 / 2 : ℂ) * AlgebraicGeometry.quadOmega g τ (fun i ↦ (ξ_j i : ℂ) + μ' j i) +
        AlgebraicGeometry.complexDot g (fun i ↦ (ξ_j i : ℂ) + μ' j i) (z j + μ'' j))
  have hf : ∀ j : Fin n, Summable (fun ξ_j : Fin g → ℤ ↦ ‖f j ξ_j‖) :=
    fun j ↦ summable_norm_thetaCharTerm hτ (μ' j) (μ'' j) (z j)
  change (∑' ξ : Fin n → Fin g → ℤ, ∏ j : Fin n, f j (ξ j)) = _
  rw [(summable_norm_prod_of_summable_norm f hf).2]
  exact Finset.prod_congr rfl fun j _ ↦
    (thetaChar_riemannTheta_eq_cexpTwoPiI_tsum g hτ (μ' j) (μ'' j) (z j)).symm

end IgusaSummand

/-! ### Reflection Shift and RHS Fiber Evaluation -/

section ReflectionFiber

private lemma cast_reflectionAction_apply {n g : ℕ} (p : Fin n → Fin g → ℤ) (j : Fin n)
    (i : Fin g) :
    ((reflectionAction ℚ n (fun j' i' ↦ (p j' i' : ℚ)) j i : ℚ) : ℂ) =
      reflectionAction ℂ n (fun j' i' ↦ (p j' i' : ℂ)) j i := by
  simp [reflectionAction_apply]

/-- Algebraic invariance of `igusaPhi` under `S_n`-reflection on the summation variable `p`
shifted by the diagonal rational characteristic `diagRatCharVec n m'`. -/
theorem igusaPhi_reflection_shift {n g : ℕ} [NeZero n] (τ : Matrix (Fin g) (Fin g) ℂ)
    (μ' μ'' z : Fin n → Fin g → ℂ) (p : Fin n → Fin g → ℤ)
    (m' : Fin g → ZMod (cycleNumber n)) :
    igusaPhi τ μ' μ'' z
        (reflectionAction ℚ n (fun j i ↦ (p j i : ℚ)) + diagRatCharVec n m') =
      ∏ j : Fin n,
        cexpTwoPiI
          ((1 / 2 : ℂ) *
              AlgebraicGeometry.quadOmega g τ
                (fun i ↦
                  (p j i : ℂ) + reflectionAction ℂ n μ' j i +
                    ratCharVec (cycleNumber n) m' i) +
            AlgebraicGeometry.complexDot g
              (fun i ↦
                (p j i : ℂ) + reflectionAction ℂ n μ' j i +
                  ratCharVec (cycleNumber n) m' i)
              (reflectionAction ℂ n z j + reflectionAction ℂ n μ'' j)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let pC : Fin n → Fin g → ℂ := fun j i ↦ (p j i : ℂ)
  let u : Fin n → Fin g → ℂ :=
    fun j i ↦ pC j i + reflectionAction ℂ n μ' j i + ratCharVec (cycleNumber n) m' i
  let v : Fin n → Fin g → ℂ := fun j ↦ reflectionAction ℂ n z j + reflectionAction ℂ n μ'' j
  have hru : ∀ j : Fin n,
      (fun i ↦
        ((reflectionAction ℚ n (fun j' i' ↦ (p j' i' : ℚ)) + diagRatCharVec n m') j i : ℂ) +
          μ' j i) = reflectionAction ℂ n u j := fun j ↦ by
    have hu_eq : u = pC + reflectionAction ℂ n μ' + (fun _ ↦ ratCharVec (cycleNumber n) m') := rfl
    rw [hu_eq, reflectionAction_add, reflectionAction_add,
      reflectionAction_involutive ℂ n hn0 μ',
      reflectionAction_const ℂ n hn0 (ratCharVec (cycleNumber n) m')]
    ext i
    simp only [Pi.add_apply, Rat.cast_add, cast_reflectionAction_apply,
      cast_diagRatCharVec_apply, pC]; ring
  have hzw : ∀ j : Fin n, z j + μ'' j = reflectionAction ℂ n v j := fun j ↦ by
    have hv_eq : v = reflectionAction ℂ n (z + μ'') := by rw [reflectionAction_add]; rfl
    rw [hv_eq, reflectionAction_involutive ℂ n hn0 (z + μ'')]; rfl
  rw [igusaPhi_apply, ← cexpTwoPiI_sum]
  conv_rhs => rw [← cexpTwoPiI_sum]
  congr 1; simp_rw [hru, hzw, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_quadOmega_reflectionAction hn0 τ u, sum_complexDot_reflectionAction hn0 u v]

/-- Fiber evaluation of the right-hand side of `igusa_lattice_lemma` at `(m', m'')` in terms of
products of Riemann theta functions with reflected and shifted characteristics. -/
theorem igusa_rhs_fiber_eq_prod_theta {n g : ℕ} [NeZero n] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSiegelUpperHalf) (μ' μ'' z : Fin n → Fin g → ℂ)
    (m' m'' : Fin g → ZMod (cycleNumber n)) :
    (∑' p : Fin n → Fin g → ℤ,
      dualCharOfZMod m''
        (QuotientAddGroup.mk
          (⟨(intTupleEquivLatticeL2 (Nat.pos_of_ne_zero (NeZero.ne n)) p).1,
            le_latticeL_right
              (intTupleEquivLatticeL2 (Nat.pos_of_ne_zero (NeZero.ne n)) p).2⟩ +
            diagCosetRep (Nat.pos_of_ne_zero (NeZero.ne n)) m')) *
        igusaPhi τ μ' μ'' z
          (reflectionAction ℚ n (fun j i ↦ (p j i : ℚ)) + diagRatCharVec n m')) =
      cexpTwoPiI
          (-AlgebraicGeometry.complexDot g (∑ j : Fin n, μ' j)
              (ratCharVec (cycleNumber n) m'') +
            ((dualCharMultiplier n : ℂ) * (cycleNumber n : ℂ) - (n : ℂ)) *
              AlgebraicGeometry.complexDot g (ratCharVec (cycleNumber n) m')
                (ratCharVec (cycleNumber n) m'')) *
        ∏ j : Fin n,
          AlgebraicGeometry.thetaChar g τ (AlgebraicGeometry.riemannTheta g τ)
            (reflectionAction ℂ n μ' j + ratCharVec (cycleNumber n) m')
            (reflectionAction ℂ n μ'' j + ratCharVec (cycleNumber n) m'')
            (reflectionAction ℂ n z j) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let a' := ratCharVec (cycleNumber n) m'
  let a'' := ratCharVec (cycleNumber n) m''
  let ν' := reflectionAction ℂ n μ'
  let ν'' := reflectionAction ℂ n μ''
  let w := reflectionAction ℂ n z
  let phase : ℂ := cexpTwoPiI
    (-AlgebraicGeometry.complexDot g (∑ j : Fin n, μ' j) a'' +
      ((dualCharMultiplier n : ℂ) * (cycleNumber n : ℂ) - (n : ℂ)) *
        AlgebraicGeometry.complexDot g a' a'')
  have hsum_nu : ∑ j : Fin n, ν' j = ∑ j : Fin n, μ' j := sum_reflectionAction ℂ n hn0 μ'
  have hterm : ∀ p : Fin n → Fin g → ℤ,
      dualCharOfZMod m''
        (QuotientAddGroup.mk
          (⟨(intTupleEquivLatticeL2 (Nat.pos_of_ne_zero (NeZero.ne n)) p).1,
            le_latticeL_right
              (intTupleEquivLatticeL2 (Nat.pos_of_ne_zero (NeZero.ne n)) p).2⟩ +
            diagCosetRep (Nat.pos_of_ne_zero (NeZero.ne n)) m')) *
        igusaPhi τ μ' μ'' z
          (reflectionAction ℚ n (fun j i ↦ (p j i : ℚ)) + diagRatCharVec n m') =
      phase *
        igusaPhi τ (fun j ↦ ν' j + a') (fun j ↦ ν'' j + a'') w (fun j i ↦ (p j i : ℚ)) := by
    intro p
    rw [dualCharOfZMod_eval_reflection p m' m'', igusaPhi_reflection_shift, igusaPhi_apply,
      ← cexpTwoPiI_sum, ← cexpTwoPiI_sum, ← cexpTwoPiI_add, ← cexpTwoPiI_add]
    congr 1; simp only [Rat.cast_intCast]
    have hj : ∀ j : Fin n,
        AlgebraicGeometry.complexDot g (fun i ↦ (p j i : ℂ) + ν' j i + a' i)
          (w j + (ν'' j + a'')) =
        AlgebraicGeometry.complexDot g (fun i ↦ (p j i : ℂ) + ν' j i + a' i) (w j + ν'' j) +
          (AlgebraicGeometry.complexDot g (fun i ↦ (p j i : ℂ)) a'' +
            AlgebraicGeometry.complexDot g (ν' j) a'' +
            AlgebraicGeometry.complexDot g a' a'') := fun j ↦ by
      rw [show w j + (ν'' j + a'') = (w j + ν'' j) + a'' by abel,
        AlgebraicGeometry.complexDot_add_right]
      congr 1; simp only [AlgebraicGeometry.complexDot_apply]
      simp_rw [add_mul]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hdot_sum : (∑ j : Fin n, AlgebraicGeometry.complexDot g (ν' j) a'') =
        AlgebraicGeometry.complexDot g (∑ j : Fin n, μ' j) a'' := by
      simp only [AlgebraicGeometry.complexDot_apply]; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_apply i Finset.univ ν', hsum_nu]
    have hsplit_dot :
        (∑ j : Fin n, AlgebraicGeometry.complexDot g (fun i ↦ (p j i : ℂ) + ν' j i + a' i)
            (w j + (ν'' j + a''))) =
        (∑ j : Fin n, AlgebraicGeometry.complexDot g (fun i ↦ (p j i : ℂ) + ν' j i + a' i)
            (w j + ν'' j)) +
          ((∑ j : Fin n, AlgebraicGeometry.complexDot g (fun i ↦ (p j i : ℂ)) a'') +
            AlgebraicGeometry.complexDot g (∑ j : Fin n, μ' j) a'' +
            (n : ℂ) * AlgebraicGeometry.complexDot g a' a'') := by
      simp_rw [hj, Finset.sum_add_distrib]
      rw [hdot_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hp_vec : ∀ j : Fin n,
        (fun i ↦ (p j i : ℂ) + (ν' j + a') i) = fun i ↦ (p j i : ℂ) + ν' j i + a' i :=
      fun j ↦ funext fun i ↦ by simp only [Pi.add_apply]; ring
    simp_rw [hp_vec, Finset.sum_add_distrib, hsplit_dot]
    dsimp only [phase, a', a'', ν', ν'', w]; ring
  simp_rw [hterm, tsum_mul_left]
  rw [igusa_lhs_eq_prod_theta hτ (fun j ↦ ν' j + a') (fun j ↦ ν'' j + a'') w]

end ReflectionFiber

/-! ### General Theta Relations (All `n`, Even `n`, and Odd `n`) -/

section GeneralThetaRelations

/-- For even `n`, the Smith–Sogo reflection takes the form `ν_j = λ⁻¹ ∑_k μ_k - μ_j`. -/
theorem reflectionAction_of_even_eq_sub {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
    (hn : Even n) (μ : Fin n → M) (j : Fin n) :
    reflectionAction ℂ n μ j = (1 / (cycleNumber n : ℂ)) • (∑ k : Fin n, μ k) - μ j := by
  have hlam0 : (cycleNumber n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (cycleNumber_pos j.pos).ne'
  have hn_eq : (n : ℂ) = 2 * (cycleNumber n : ℂ) := by
    exact_mod_cast (two_mul_cycleNumber_of_even hn).symm
  rw [reflectionAction_apply, hn_eq]
  congr 2
  field_simp

/-- Unified general `n`-fold Riemann theta relation for all nonzero `n : ℕ`. -/
theorem general_theta_relation {n g : ℕ} [NeZero n] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSiegelUpperHalf) (μ' μ'' z : Fin n → Fin g → ℂ) :
    ((cycleNumber n : ℂ) ^ g) *
        ∏ j : Fin n,
          AlgebraicGeometry.thetaChar g τ (AlgebraicGeometry.riemannTheta g τ)
            (μ' j) (μ'' j) (z j) =
      ∑ m'' : Fin g → ZMod (cycleNumber n),
        ∑ m' : Fin g → ZMod (cycleNumber n),
          cexpTwoPiI
              (-AlgebraicGeometry.complexDot g (∑ j : Fin n, μ' j)
                  (ratCharVec (cycleNumber n) m'') +
                ((dualCharMultiplier n : ℂ) * (cycleNumber n : ℂ) - (n : ℂ)) *
                  AlgebraicGeometry.complexDot g (ratCharVec (cycleNumber n) m')
                    (ratCharVec (cycleNumber n) m'')) *
            ∏ j : Fin n,
              AlgebraicGeometry.thetaChar g τ (AlgebraicGeometry.riemannTheta g τ)
                (reflectionAction ℂ n μ' j + ratCharVec (cycleNumber n) m')
                (reflectionAction ℂ n μ'' j + ratCharVec (cycleNumber n) m'')
                (reflectionAction ℂ n z j) := by
  have hig := igusa_lattice_lemma (igusaPhi τ μ' μ'' z)
    (summable_igusaPhi_latticeL hτ μ' μ'' z)
  dsimp only at hig
  rw [igusa_lhs_eq_prod_theta hτ μ' μ'' z] at hig
  rw [hig]
  exact Finset.sum_congr rfl fun m'' _ ↦ Finset.sum_congr rfl fun m' _ ↦
    igusa_rhs_fiber_eq_prod_theta hτ μ' μ'' z m' m''

private lemma reflectionAction_zero_vec {n g : ℕ} (j : Fin n) :
    reflectionAction ℂ n (0 : Fin n → Fin g → ℂ) j = 0 := by
  simp [reflectionAction_apply]

/-- Unified general `n`-fold Riemann theta relation specialized to zero characteristics
`μ' = μ'' = 0`. -/
theorem general_theta_relation_zero_char {n g : ℕ} [NeZero n] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSiegelUpperHalf) (z : Fin n → Fin g → ℂ) :
    ((cycleNumber n : ℂ) ^ g) *
        ∏ j : Fin n,
          AlgebraicGeometry.thetaChar g τ (AlgebraicGeometry.riemannTheta g τ) 0 0 (z j) =
      ∑ m'' : Fin g → ZMod (cycleNumber n),
        ∑ m' : Fin g → ZMod (cycleNumber n),
          cexpTwoPiI
              (((dualCharMultiplier n : ℂ) * (cycleNumber n : ℂ) - (n : ℂ)) *
                AlgebraicGeometry.complexDot g (ratCharVec (cycleNumber n) m')
                  (ratCharVec (cycleNumber n) m'')) *
            ∏ j : Fin n,
              AlgebraicGeometry.thetaChar g τ (AlgebraicGeometry.riemannTheta g τ)
                (ratCharVec (cycleNumber n) m') (ratCharVec (cycleNumber n) m'')
                (reflectionAction ℂ n z j) := by
  simpa [reflectionAction_zero_vec, AlgebraicGeometry.complexDot_zero_left] using
    general_theta_relation hτ 0 0 z

/-- Even-`n` general Riemann theta relation with the halved phase coefficient `-λ(n)` on
`a' · a''`. -/
theorem even_general_theta_relation {n g : ℕ} [NeZero n] (hn : Even n)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSiegelUpperHalf) (μ' μ'' z : Fin n → Fin g → ℂ) :
    ((cycleNumber n : ℂ) ^ g) *
        ∏ j : Fin n,
          AlgebraicGeometry.thetaChar g τ (AlgebraicGeometry.riemannTheta g τ)
            (μ' j) (μ'' j) (z j) =
      ∑ m'' : Fin g → ZMod (cycleNumber n),
        ∑ m' : Fin g → ZMod (cycleNumber n),
          cexpTwoPiI
              (-AlgebraicGeometry.complexDot g
                ((∑ j : Fin n, μ' j) + (cycleNumber n : ℂ) • ratCharVec (cycleNumber n) m')
                (ratCharVec (cycleNumber n) m'')) *
            ∏ j : Fin n,
              AlgebraicGeometry.thetaChar g τ (AlgebraicGeometry.riemannTheta g τ)
                (reflectionAction ℂ n μ' j + ratCharVec (cycleNumber n) m')
                (reflectionAction ℂ n μ'' j + ratCharVec (cycleNumber n) m'')
                (reflectionAction ℂ n z j) := by
  rw [general_theta_relation hτ μ' μ'' z]
  refine Finset.sum_congr rfl fun m'' _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
  have h2lam : (n : ℂ) = 2 * (cycleNumber n : ℂ) := by
    exact_mod_cast (two_mul_cycleNumber_of_even hn).symm
  rw [dualCharMultiplier_of_even hn, Nat.cast_one, one_mul, h2lam]
  congr 2
  simp only [AlgebraicGeometry.complexDot_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- Even-`n` general Riemann theta relation specialized to zero characteristics `μ' = μ'' = 0`. -/
theorem even_zero_char_theta_relation {n g : ℕ} [NeZero n] (hn : Even n)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSiegelUpperHalf) (z : Fin n → Fin g → ℂ) :
    ((cycleNumber n : ℂ) ^ g) *
        ∏ j : Fin n,
          AlgebraicGeometry.thetaChar g τ (AlgebraicGeometry.riemannTheta g τ) 0 0 (z j) =
      ∑ m'' : Fin g → ZMod (cycleNumber n),
        ∑ m' : Fin g → ZMod (cycleNumber n),
          cexpTwoPiI
              (-(cycleNumber n : ℂ) *
                AlgebraicGeometry.complexDot g (ratCharVec (cycleNumber n) m')
                  (ratCharVec (cycleNumber n) m'')) *
            ∏ j : Fin n,
              AlgebraicGeometry.thetaChar g τ (AlgebraicGeometry.riemannTheta g τ)
                (ratCharVec (cycleNumber n) m') (ratCharVec (cycleNumber n) m'')
                (reflectionAction ℂ n z j) := by
  have heven := even_general_theta_relation hn hτ 0 0 z
  simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add, reflectionAction_zero_vec] at heven
  rw [heven]
  refine Finset.sum_congr rfl fun m'' _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
  congr 2
  simp only [AlgebraicGeometry.complexDot_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]
  ring

private lemma odd_phase_coeff_eq {n : ℕ} (hn : Odd n) :
    (dualCharMultiplier n : ℂ) * (cycleNumber n : ℂ) - (n : ℂ) =
      ((n * (n - 1) / 2 : ℕ) : ℂ) := by
  rcases hn with ⟨k, rfl⟩
  have hod : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [dualCharMultiplier_of_odd hod, cycleNumber_of_odd hod,
    show (2 * k + 1 + 1) / 2 = k + 1 by omega,
    show (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k by
      rw [show 2 * k + 1 - 1 = 2 * k by omega,
        show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring,
        Nat.mul_div_right _ zero_lt_two]]
  push_cast; ring

/-- Odd-`n` general Riemann theta relation with the exact `n(n - 1)/2` phase coefficient on
`a' · a''`. -/
theorem odd_general_theta_relation {n g : ℕ} (hn : Odd n) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSiegelUpperHalf) (μ' μ'' z : Fin n → Fin g → ℂ) :
    have : NeZero n := ⟨hn.pos.ne'⟩
    ((cycleNumber n : ℂ) ^ g) *
        ∏ j : Fin n,
          AlgebraicGeometry.thetaChar g τ (AlgebraicGeometry.riemannTheta g τ)
            (μ' j) (μ'' j) (z j) =
      ∑ m'' : Fin g → ZMod (cycleNumber n),
        ∑ m' : Fin g → ZMod (cycleNumber n),
          cexpTwoPiI
              (-AlgebraicGeometry.complexDot g (∑ j : Fin n, μ' j)
                  (ratCharVec (cycleNumber n) m'') +
                ((n * (n - 1) / 2 : ℕ) : ℂ) *
                  AlgebraicGeometry.complexDot g (ratCharVec (cycleNumber n) m')
                    (ratCharVec (cycleNumber n) m'')) *
            ∏ j : Fin n,
              AlgebraicGeometry.thetaChar g τ (AlgebraicGeometry.riemannTheta g τ)
                (reflectionAction ℂ n μ' j + ratCharVec (cycleNumber n) m')
                (reflectionAction ℂ n μ'' j + ratCharVec (cycleNumber n) m'')
                (reflectionAction ℂ n z j) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  simpa only [odd_phase_coeff_eq hn] using general_theta_relation hτ μ' μ'' z

/-- Odd-`n` general Riemann theta relation specialized to zero characteristics `μ' = μ'' = 0`. -/
theorem odd_zero_char_theta_relation {n g : ℕ} (hn : Odd n) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSiegelUpperHalf) (z : Fin n → Fin g → ℂ) :
    have : NeZero n := ⟨hn.pos.ne'⟩
    ((cycleNumber n : ℂ) ^ g) *
        ∏ j : Fin n,
          AlgebraicGeometry.thetaChar g τ (AlgebraicGeometry.riemannTheta g τ) 0 0 (z j) =
      ∑ m'' : Fin g → ZMod (cycleNumber n),
        ∑ m' : Fin g → ZMod (cycleNumber n),
          cexpTwoPiI
              (((n * (n - 1) / 2 : ℕ) : ℂ) *
                AlgebraicGeometry.complexDot g (ratCharVec (cycleNumber n) m')
                  (ratCharVec (cycleNumber n) m'')) *
            ∏ j : Fin n,
              AlgebraicGeometry.thetaChar g τ (AlgebraicGeometry.riemannTheta g τ)
                (ratCharVec (cycleNumber n) m') (ratCharVec (cycleNumber n) m'')
                (reflectionAction ℂ n z j) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  simpa only [odd_phase_coeff_eq hn] using general_theta_relation_zero_char hτ z

end GeneralThetaRelations

/-! ### Classical Quartic Theta Relations of Smith and Jacobi -/

section ClassicalQuarticRelations

private noncomputable def zmod2EquivFin1Cycle4 : ZMod 2 ≃ (Fin 1 → ZMod (cycleNumber 4)) where
  toFun α _ := (α.val : ZMod (cycleNumber 4))
  invFun m := ((m 0).val : ZMod 2)
  left_inv α := by
    have h4 : cycleNumber 4 = 2 := cycleNumber_table.2.1
    dsimp only; rw [ZMod.val_natCast_of_lt (h4.symm ▸ ZMod.val_lt α), ZMod.natCast_zmod_val]
  right_inv m := by
    have h4 : cycleNumber 4 = 2 := cycleNumber_table.2.1
    ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
    dsimp only; rw [ZMod.val_natCast_of_lt (h4 ▸ ZMod.val_lt (m 0)), ZMod.natCast_zmod_val]

private lemma ratCharVec_zmod2Equiv (α : ZMod 2) :
    ratCharVec (cycleNumber 4) (zmod2EquivFin1Cycle4 α) = fun _ ↦ (α.val : ℂ) / 2 := by
  have h4 : cycleNumber 4 = 2 := cycleNumber_table.2.1
  have hlt : α.val < cycleNumber 4 := h4.symm ▸ ZMod.val_lt α
  ext i
  rw [ratCharVec_apply]
  change ((α.val : ZMod (cycleNumber 4)).val : ℂ) / (cycleNumber 4 : ℂ) = (α.val : ℂ) / 2
  rw [ZMod.val_natCast_of_lt hlt, h4, Nat.cast_ofNat]

/-- Smith's quartic theta relation in summed form over `α, β : ZMod 2`. -/
theorem smith_quartic_theta_relation_sum {τ : ℂ} (hτ : 0 < τ.im) (x : Fin 4 → ℂ) :
    2 * ∏ j : Fin 4, jacobiHalfTheta 0 0 (x j) τ =
      ∑ α : ZMod 2, ∑ β : ZMod 2,
        cexpTwoPiI (-((α.val : ℂ) * (β.val : ℂ)) / 2) *
          ∏ j : Fin 4, jacobiHalfTheta α β ((x ᵥ* smithMatrixS ℂ) j) τ := by
  have hev := even_zero_char_theta_relation (n := 4) (g := 1) (by decide : Even 4)
    ((isSiegelUpperHalf_one_iff τ).mpr hτ) (fun j _ ↦ x j)
  have h4 : cycleNumber 4 = 2 := cycleNumber_table.2.1
  have hlhs :
      ((cycleNumber 4 : ℂ) ^ 1) *
          ∏ j : Fin 4,
            AlgebraicGeometry.thetaChar 1 (Matrix.of fun _ _ ↦ τ)
              (AlgebraicGeometry.riemannTheta 1 (Matrix.of fun _ _ ↦ τ)) 0 0 (fun _ ↦ x j) =
        2 * ∏ j : Fin 4, jacobiHalfTheta 0 0 (x j) τ := by
    rw [h4, pow_one, Nat.cast_ofNat]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [jacobiHalfTheta_apply, ellipticThetaChar_apply, ZMod.val_zero, Nat.cast_zero, zero_div]
    rfl
  rw [hlhs] at hev
  rw [hev, Finset.sum_comm, ← zmod2EquivFin1Cycle4.sum_comp]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← zmod2EquivFin1Cycle4.sum_comp]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [ratCharVec_zmod2Equiv α, ratCharVec_zmod2Equiv β]
  have hphase : -(cycleNumber 4 : ℂ) * AlgebraicGeometry.complexDot 1
      (fun _ ↦ (α.val : ℂ) / 2) (fun _ ↦ (β.val : ℂ) / 2) =
      -((α.val : ℂ) * (β.val : ℂ)) / 2 := by
    rw [h4, AlgebraicGeometry.complexDot_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    push_cast; ring
  rw [hphase]; congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have harg : reflectionAction ℂ 4 (fun j' (_ : Fin 1) ↦ x j') j =
      fun (_ : Fin 1) ↦ (x ᵥ* smithMatrixS ℂ) j := by
    ext i; rw [vecMul_reflectionMatrixS_apply ℂ 4 x j]
    simp only [reflectionAction_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [harg, jacobiHalfTheta_apply, ellipticThetaChar_apply]

/-- Smith's classical quartic theta relation (`eq. (1.10)`). -/
theorem smith_quartic_theta_relation {τ : ℂ} (hτ : 0 < τ.im) (x : Fin 4 → ℂ) :
    2 * ∏ j : Fin 4, jacobiHalfTheta 0 0 (x j) τ =
      (∏ j : Fin 4, jacobiHalfTheta 0 0 ((x ᵥ* smithMatrixS ℂ) j) τ) +
        (∏ j : Fin 4, jacobiHalfTheta 0 1 ((x ᵥ* smithMatrixS ℂ) j) τ) +
        (∏ j : Fin 4, jacobiHalfTheta 1 0 ((x ᵥ* smithMatrixS ℂ) j) τ) -
        (∏ j : Fin 4, jacobiHalfTheta 1 1 ((x ᵥ* smithMatrixS ℂ) j) τ) := by
  rw [smith_quartic_theta_relation_sum hτ x]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hne : (0 : ZMod 2) ≠ 1 := by decide
  rw [huniv, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
  simp only [ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, mul_zero,
    neg_zero, zero_div, cexpTwoPiI_zero, one_mul, mul_one, cexpTwoPiI_neg_half, neg_one_mul]
  ring

private lemma neg_first_vecMul_smithMatrixS (z : Fin 4 → ℂ) :
    let x : Fin 4 → ℂ := fun j ↦ if j = 0 then -z 0 else z j
    (x ᵥ* smithMatrixS ℂ) 0 = (z ᵥ* jacobiMatrixA ℂ) 0 ∧
      (x ᵥ* smithMatrixS ℂ) 1 = -(z ᵥ* jacobiMatrixA ℂ) 1 ∧
      (x ᵥ* smithMatrixS ℂ) 2 = -(z ᵥ* jacobiMatrixA ℂ) 2 ∧
      (x ᵥ* smithMatrixS ℂ) 3 = -(z ᵥ* jacobiMatrixA ℂ) 3 := by
  intro x
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four,
      smithMatrixS_eq_explicit ℂ two_ne_zero, jacobiMatrixA_apply, Matrix.of_apply, x];
      norm_num) <;>
    ring

private lemma prod_four_neg_three (f : ℂ → ℂ) (hf : ∀ w, f (-w) = f w)
    (u v : Fin 4 → ℂ) (h0 : u 0 = v 0) (h1 : u 1 = -v 1) (h2 : u 2 = -v 2) (h3 : u 3 = -v 3) :
    (∏ j : Fin 4, f (u j)) = ∏ j : Fin 4, f (v j) := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four, h0, h1, h2, h3, hf, hf, hf]

/-- Jacobi's classical quartic theta relation (`eq. (1.6)`). -/
theorem jacobi_quartic_theta_relation_A {τ : ℂ} (hτ : 0 < τ.im) (z : Fin 4 → ℂ) :
    2 * ∏ j : Fin 4, jacobiHalfTheta 0 0 (z j) τ =
      (∏ j : Fin 4, jacobiHalfTheta 0 0 ((z ᵥ* jacobiMatrixA ℂ) j) τ) +
        (∏ j : Fin 4, jacobiHalfTheta 0 1 ((z ᵥ* jacobiMatrixA ℂ) j) τ) +
        (∏ j : Fin 4, jacobiHalfTheta 1 0 ((z ᵥ* jacobiMatrixA ℂ) j) τ) +
        (∏ j : Fin 4, jacobiHalfTheta 1 1 ((z ᵥ* jacobiMatrixA ℂ) j) τ) := by
  let x : Fin 4 → ℂ := fun j ↦ if j = 0 then -z 0 else z j
  have hsmith := smith_quartic_theta_relation hτ x
  obtain ⟨h0, h1, h2, h3⟩ := neg_first_vecMul_smithMatrixS z
  have hlhs : (∏ j : Fin 4, jacobiHalfTheta 0 0 (x j) τ) =
      ∏ j : Fin 4, jacobiHalfTheta 0 0 (z j) τ := by
    rw [Fin.prod_univ_four, Fin.prod_univ_four, show x 0 = -z 0 by simp [x],
      show x 1 = z 1 by simp [x], show x 2 = z 2 by simp [x], show x 3 = z 3 by simp [x],
      jacobiHalfTheta_zero_zero_neg hτ]
  have hp00 := prod_four_neg_three (fun w ↦ jacobiHalfTheta 0 0 w τ)
    (jacobiHalfTheta_zero_zero_neg hτ) (x ᵥ* smithMatrixS ℂ) (z ᵥ* jacobiMatrixA ℂ) h0 h1 h2 h3
  have hp01 := prod_four_neg_three (fun w ↦ jacobiHalfTheta 0 1 w τ)
    (jacobiHalfTheta_zero_one_neg hτ) (x ᵥ* smithMatrixS ℂ) (z ᵥ* jacobiMatrixA ℂ) h0 h1 h2 h3
  have hp10 := prod_four_neg_three (fun w ↦ jacobiHalfTheta 1 0 w τ)
    (jacobiHalfTheta_one_zero_neg hτ) (x ᵥ* smithMatrixS ℂ) (z ᵥ* jacobiMatrixA ℂ) h0 h1 h2 h3
  have hp11 : (∏ j : Fin 4, jacobiHalfTheta 1 1 ((x ᵥ* smithMatrixS ℂ) j) τ) =
      -∏ j : Fin 4, jacobiHalfTheta 1 1 ((z ᵥ* jacobiMatrixA ℂ) j) τ := by
    rw [Fin.prod_univ_four, Fin.prod_univ_four, h0, h1, h2, h3,
      jacobiHalfTheta_one_one_neg hτ, jacobiHalfTheta_one_one_neg hτ,
      jacobiHalfTheta_one_one_neg hτ]
    ring
  rw [hlhs, hp00, hp01, hp10, hp11] at hsmith
  linear_combination hsmith

/-- Jacobi's famous quartic identity
`ϑ_{00}^4 + ϑ_{11}^4 = ϑ_{01}^4 + ϑ_{10}^4` (`eq. (1.13)`). -/
theorem jacobi_quartic_theta_identity {τ : ℂ} (hτ : 0 < τ.im) (x : ℂ) :
    jacobiHalfTheta 0 0 x τ ^ 4 + jacobiHalfTheta 1 1 x τ ^ 4 =
      jacobiHalfTheta 0 1 x τ ^ 4 + jacobiHalfTheta 1 0 x τ ^ 4 := by
  have hsmith := smith_quartic_theta_relation hτ (fun _ ↦ x)
  have hconst : (fun _ : Fin 4 ↦ x) ᵥ* smithMatrixS ℂ = fun _ ↦ x :=
    (reflectionAction_eq_vecMul ℂ 4 (fun _ ↦ x)).symm.trans
      (reflectionAction_const ℂ 4 (by norm_num) x)
  simp only [hconst, Finset.prod_const, Finset.card_fin] at hsmith
  linear_combination hsmith

end ClassicalQuarticRelations

end Papers.arxiv_2412_06076
