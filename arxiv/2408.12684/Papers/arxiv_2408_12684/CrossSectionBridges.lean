module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Egorov, "Virtual Braids and Cluster
   Algebras", arXiv:2408.12684v1 (https://arxiv.org/abs/2408.12684). Copyright © 2024 Andrey
   Egorov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12684.ClusterMutations
public import Papers.arxiv_2408_12684.VirtualBraidRep
public import Papers.arxiv_2408_12684.FlatBraidRep

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cross-Section Bridges and Rational Denominator Tools

This module establishes the specialization bridges connecting Sections 2, 3, and 5–6 of Andrey
Egorov, *"Virtual braids and cluster algebras"* (`arXiv:2408.12684v1`), together with shared
block-embedding and linear-polynomial non-vanishing lemmas used in Section 4, all under standard
Lean axioms.

## Main declarations

- **Section 2 $\to$ 3 bridges**: `mapsPoint_phiYOp_of_opSFour`,
  `mapsPoint_psiYOp_of_opSFour_inv`, `mapsPoint_opS_two_zero_iff`.
- **Section 3 $\to$ 5–6 reciprocal-pair bridges**: `invPairVec`, `invPairVec_even`,
  `invPairVec_odd`, `invPairVec_two`, `mapsPoint_opSFour_invPair`,
  `mapsPoint_opSFour_inv_invPair`, `mapsPoint_opSFour_sq_invPair`, `mapsPoint_opS_invPair`,
  `mapsPoint_opT_invPair`.
- **Shared Section 4 denominator & block helpers**: `EvalAt.aeval_linear_denom_ne_zero`,
  `EvalAt.aeval_denom_ne_zero_of_aeval`, `lt_or_gt_of_ne_blockSixEmb`, `opT_toEquiv_rfX`,
  `opT_mul_left_coord_active`, `opT_mul_left_coord_other`, `blockSixEmb_eq_blockFourEmb_i`,
  `blockSixEmb_eq_blockFourEmb_j`.

## Source correspondence

- Section 3 (`arXiv:2408.12684v1`, line 391): specialization bridge from $\varphi, \psi$ to
  $S, S^{-1}$.
- Section 5 (`arXiv:2408.12684v1`, lines 667–684) & Section 6 (lines 761–771): invariant
  reciprocal-pair subspace $(z_1, z_1^{-1}, z_3, z_3^{-1})$ linking $S, T$ to $R_i, V_i$.
-/

public section

namespace Papers.arxiv_2408_12684

open PaperLib

/-! ### 1. Denominator Non-Vanishing and Block-Embedding Helpers -/

section Helpers

private lemma not_dvd_of_aeval {K Ω : Type*} [Field K] [CommRing Ω] [Algebra K Ω] {m : ℕ}
    {q P : MvPolynomial (Fin m) K} (w : Fin m → Ω) (hq : MvPolynomial.aeval w q = 0)
    (hP : MvPolynomial.aeval w P ≠ 0) : ¬ q ∣ P := by
  rintro ⟨r, rfl⟩
  exact hP (by rw [map_mul, hq, zero_mul])

private lemma prime_C_mul_X_add_of_notMem {K : Type*} [Field K] {m : ℕ} (a : Fin m)
    (A B : MvPolynomial {k : Fin m // k ≠ a} K) (hA : A ≠ 0) (hrel : IsRelPrime B A) :
    Prime (MvPolynomial.rename Subtype.val A * MvPolynomial.X a +
      MvPolynomial.rename Subtype.val B) := by
  let σ := {k : Fin m // k ≠ a}
  let e : Option σ ≃ Fin m :=
    { toFun := fun x ↦ Option.elim x a Subtype.val
      invFun := fun k ↦ if hk : k = a then none else some ⟨k, hk⟩
      left_inv := fun x ↦ by cases x with | none => simp | some y => simp [y.2]
      right_inv := fun k ↦ by by_cases hk : k = a <;> simp [hk] }
  let Ψ : MvPolynomial (Fin m) K ≃ₐ[K] Polynomial (MvPolynomial σ K) :=
    (MvPolynomial.renameEquiv K e.symm).trans (MvPolynomial.optionEquivLeft K σ)
  have hΨ_Xa : Ψ (MvPolynomial.X a) = Polynomial.X := by
    simp [Ψ, e, MvPolynomial.renameEquiv_apply, MvPolynomial.optionEquivLeft_X_none]
  have hΨ_ren (C : MvPolynomial σ K) : Ψ (MvPolynomial.rename Subtype.val C) = Polynomial.C C := by
    have hcomp : Ψ.toAlgHom.comp (MvPolynomial.rename (Subtype.val : σ → Fin m)) =
        IsScalarTower.toAlgHom K (MvPolynomial σ K) (Polynomial (MvPolynomial σ K)) := by
      apply MvPolynomial.algHom_ext
      intro x
      change Ψ (MvPolynomial.rename (Subtype.val : σ → Fin m) (MvPolynomial.X x)) =
        Polynomial.C (MvPolynomial.X x)
      rw [MvPolynomial.rename_X]
      have hx : x.1 ≠ a := x.2
      simp [Ψ, e, hx]
    simpa [IsScalarTower.toAlgHom_apply] using DFunLike.congr_fun hcomp C
  have hp_irr : Irreducible (Polynomial.C A * Polynomial.X + Polynomial.C B) := by
    have hdeg1 : (Polynomial.C A * Polynomial.X + Polynomial.C B).degree = 1 := by
      rw [Polynomial.degree_add_C (by rw [Polynomial.degree_C_mul_X hA]; decide),
        Polynomial.degree_C_mul_X hA]
    refine Polynomial.irreducible_of_degree_eq_one_of_isRelPrime_coeff hdeg1 ?_
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    simpa using hrel
  have hmap_eq : Ψ (MvPolynomial.rename Subtype.val A * MvPolynomial.X a +
      MvPolynomial.rename Subtype.val B) = Polynomial.C A * Polynomial.X + Polynomial.C B := by
    rw [map_add, map_mul, hΨ_Xa, hΨ_ren, hΨ_ren]
  exact ((MulEquiv.irreducible_iff Ψ.toMulEquiv).mp (hmap_eq ▸ hp_irr)).prime

/-- Evaluation of `1 : RatFun K m` at any point `u` is `1`. -/
lemma evalAt_one_rf {K L : Type*} [Field K] [Field L] [Algebra K L] {m : ℕ}
    (u : Fin m → L) : EvalAt u (1 : RatFun K m) (1 : L) := by
  simpa using evalAt_scalar (K := K) (L := L) u 1

/-- Converting `algebraMap _ (RatFun K m) (MvPolynomial.X k)` to `rfX K m k`. -/
lemma algebraMap_X_eq_rfX {K : Type*} [Field K] {m : ℕ} (k : Fin m) :
    algebraMap (MvPolynomial (Fin m) K) (RatFun K m) (MvPolynomial.X k) = rfX K m k :=
  (MvPolynomial.fractionRingX_apply K (Fin m) k).symm

/-- `rfX K m k + 1 ≠ 0` in `RatFun K m`. -/
lemma rfX_add_one_ne_zero (K : Type*) [Field K] {m : ℕ} (k : Fin m) :
    rfX K m k + 1 ≠ 0 :=
  ne_zero_of_evalAt_ne_zero
    ((evalAt_rfX (0 : Fin m → K) k).add (evalAt_one_rf 0)) (by simp)

/-- Non-vanishing of `1 + rfX a + rfX b` and `1 - rfX a * rfX b + rfX c` in `RatFun K m`. -/
lemma rfX_denom_ne_zero (K : Type*) [Field K] {m : ℕ} (a b c : Fin m) :
    (1 + rfX K m a + rfX K m b ≠ 0) ∧ (1 - rfX K m a * rfX K m b + rfX K m c ≠ 0) :=
  ⟨ne_zero_of_evalAt_ne_zero
      (((evalAt_one_rf (0 : Fin m → K)).add (evalAt_rfX 0 a)).add (evalAt_rfX 0 b)) (by simp),
   ne_zero_of_evalAt_ne_zero
      (((evalAt_one_rf (0 : Fin m → K)).sub
        ((evalAt_rfX 0 a).mul (evalAt_rfX 0 b))).add (evalAt_rfX 0 c)) (by simp)⟩

/-- Prime-denominator non-vanishing criterion using an auxiliary homomorphism evaluation `w` to
exclude divisibility `q ∣ P`. -/
theorem EvalAt.aeval_denom_ne_zero_of_aeval {K L Ω : Type*} [Field K] [Field L] [Algebra K L]
    [CommRing Ω] [Algebra K Ω] {m : ℕ} {u : Fin m → L} {P Q q : MvPolynomial (Fin m) K} {v : L}
    (hev : EvalAt u
      (algebraMap (MvPolynomial (Fin m) K) (RatFun K m) P /
        algebraMap (MvPolynomial (Fin m) K) (RatFun K m) Q) v)
    (hQ : Q ≠ 0) (hq : Prime q) (hqQ : q ∣ Q)
    (w : Fin m → Ω) (hqw : MvPolynomial.aeval w q = 0) (hPw : MvPolynomial.aeval w P ≠ 0) :
    MvPolynomial.aeval u q ≠ 0 :=
  hev.aeval_denom_ne_zero_of_prime hQ hq hqQ (not_dvd_of_aeval w hqw hPw)

/-- Specialization criterion for linear-in-`a` denominators
`Q = MvPolynomial.rename Subtype.val A * MvPolynomial.X a + MvPolynomial.rename Subtype.val B`. -/
theorem EvalAt.aeval_linear_denom_ne_zero {K L Ω : Type*} [Field K] [Field L] [Algebra K L]
    [CommRing Ω] [Algebra K Ω] {m : ℕ} {u : Fin m → L} {a : Fin m}
    (A B : MvPolynomial {k : Fin m // k ≠ a} K) (P Q : MvPolynomial (Fin m) K) {v : L}
    (hA : A ≠ 0) (hrel : IsRelPrime B A)
    (hQ_eq : Q = MvPolynomial.rename Subtype.val A * MvPolynomial.X a +
      MvPolynomial.rename Subtype.val B)
    (hev : EvalAt u
      (algebraMap (MvPolynomial (Fin m) K) (RatFun K m) P /
        algebraMap (MvPolynomial (Fin m) K) (RatFun K m) Q) v)
    (w : Fin m → Ω) (hQw : MvPolynomial.aeval w Q = 0) (hPw : MvPolynomial.aeval w P ≠ 0) :
    MvPolynomial.aeval u Q ≠ 0 := by
  have hQ_nz : Q ≠ 0 := fun h0 ↦ hPw (by
    have hp : Prime (MvPolynomial.rename Subtype.val A * MvPolynomial.X a +
        MvPolynomial.rename Subtype.val B) := prime_C_mul_X_add_of_notMem a A B hA hrel
    rw [← hQ_eq, h0] at hp
    exact absurd hp not_prime_zero)
  have hp : Prime Q := hQ_eq ▸ prime_C_mul_X_add_of_notMem a A B hA hrel
  exact hev.aeval_denom_ne_zero_of_aeval hQ_nz hp dvd_rfl w hQw hPw

/-- Specialization criterion for monic linear-in-`a` denominators
`Q = MvPolynomial.X a + MvPolynomial.rename Subtype.val B`. -/
theorem EvalAt.aeval_X_add_ne_zero {K L Ω : Type*} [Field K] [Field L] [Algebra K L]
    [CommRing Ω] [Algebra K Ω] {m : ℕ} {u : Fin m → L} {a : Fin m}
    (B : MvPolynomial {k : Fin m // k ≠ a} K) (P Q : MvPolynomial (Fin m) K) {v : L}
    (hQ_eq : Q = MvPolynomial.X a + MvPolynomial.rename Subtype.val B)
    (hev : EvalAt u
      (algebraMap (MvPolynomial (Fin m) K) (RatFun K m) P /
        algebraMap (MvPolynomial (Fin m) K) (RatFun K m) Q) v)
    (w : Fin m → Ω) (hQw : MvPolynomial.aeval w Q = 0) (hPw : MvPolynomial.aeval w P ≠ 0) :
    MvPolynomial.aeval u Q ≠ 0 :=
  hev.aeval_linear_denom_ne_zero 1 B P Q one_ne_zero (IsUnit.isRelPrime_right isUnit_one)
    (by simp only [map_one, one_mul]; exact hQ_eq) w hQw hPw

/-- Index `k : Fin (2 * n)` outside the 6-coordinate block `blockSixEmb hij` satisfies
`k.1 < 2 * i.1 ∨ 2 * i.1 + 5 < k.1`. -/
theorem lt_or_gt_of_ne_blockSixEmb {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1)
    {k : Fin (2 * n)} (h0 : k ≠ blockSixEmb hij 0) (h1 : k ≠ blockSixEmb hij 1)
    (h2 : k ≠ blockSixEmb hij 2) (h3 : k ≠ blockSixEmb hij 3) (h4 : k ≠ blockSixEmb hij 4)
    (h5 : k ≠ blockSixEmb hij 5) :
    k.1 < 2 * i.1 ∨ 2 * i.1 + 5 < k.1 := by
  by_contra hmid
  have hbd : 2 * i.1 ≤ k.1 ∧ k.1 ≤ 2 * i.1 + 5 := by omega
  have hcase : k.1 = 2 * i.1 ∨ k.1 = 2 * i.1 + 1 ∨ k.1 = 2 * i.1 + 2 ∨
      k.1 = 2 * i.1 + 3 ∨ k.1 = 2 * i.1 + 4 ∨ k.1 = 2 * i.1 + 5 := by omega
  rcases hcase with h | h | h | h | h | h
  · exact h0 (Fin.ext (by rw [blockSixEmb_val]; exact h))
  · exact h1 (Fin.ext (by rw [blockSixEmb_val]; exact h))
  · exact h2 (Fin.ext (by rw [blockSixEmb_val]; exact h))
  · exact h3 (Fin.ext (by rw [blockSixEmb_val]; exact h))
  · exact h4 (Fin.ext (by rw [blockSixEmb_val]; exact h))
  · exact h5 (Fin.ext (by rw [blockSixEmb_val]; exact h))

/-- Rewriting `(opT K n m).toEquiv (rfX K (2 * n) r)` to `(opT K n m).coord r`. -/
lemma opT_toEquiv_rfX {K : Type*} [Field K] {n : ℕ} (m : Fin (n - 1)) (r : Fin (2 * n)) :
    (opT K n m).toEquiv (rfX K (2 * n) r) = (opT K n m).coord r :=
  (BirationalOp.coord_def (opT K n m) r).symm

/-- Active coordinates of `opT K n m * Φ`. -/
lemma opT_mul_left_coord_active {K : Type*} [Field K] {n : ℕ} (m : Fin (n - 1))
    (Φ : BirationalOp K (2 * n)) :
    (opT K n m * Φ).coord (blockFourEmb m 0) = Φ.coord (blockFourEmb m 2) ∧
    (opT K n m * Φ).coord (blockFourEmb m 1) = Φ.coord (blockFourEmb m 3) ∧
    (opT K n m * Φ).coord (blockFourEmb m 2) = Φ.coord (blockFourEmb m 0) ∧
    (opT K n m * Φ).coord (blockFourEmb m 3) = Φ.coord (blockFourEmb m 1) := by
  rcases opT_coord K m with ⟨t0, t1, t2, t3⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [BirationalOp.coord_mul, t0, t1, t2, t3, ← BirationalOp.coord_def]

/-- Inactive coordinates of `opT K n m * Φ`. -/
lemma opT_mul_left_coord_other {K : Type*} [Field K] {n : ℕ} (m : Fin (n - 1))
    (Φ : BirationalOp K (2 * n)) {k : Fin (2 * n)} (hk : k.1 < 2 * m.1 ∨ 2 * m.1 + 3 < k.1) :
    (opT K n m * Φ).coord k = Φ.coord k := by
  rw [BirationalOp.coord_mul, opT_coord_of_other K m hk, ← BirationalOp.coord_def]

/-- Alignment of `blockSixEmb hij` coordinates `0..3` with `blockFourEmb i`. -/
lemma blockSixEmb_eq_blockFourEmb_i {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    blockSixEmb hij 0 = blockFourEmb i 0 ∧ blockSixEmb hij 1 = blockFourEmb i 1 ∧
    blockSixEmb hij 2 = blockFourEmb i 2 ∧ blockSixEmb hij 3 = blockFourEmb i 3 :=
  ⟨Fin.ext (by simp), Fin.ext (by simp), Fin.ext (by simp), Fin.ext (by simp)⟩

/-- Alignment of `blockSixEmb hij` coordinates `2..5` with `blockFourEmb j`. -/
lemma blockSixEmb_eq_blockFourEmb_j {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    blockSixEmb hij 2 = blockFourEmb j 0 ∧ blockSixEmb hij 3 = blockFourEmb j 1 ∧
    blockSixEmb hij 4 = blockFourEmb j 2 ∧ blockSixEmb hij 5 = blockFourEmb j 3 :=
  ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega),
   Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩

end Helpers

/-! ### 2. Cross-Section Bridges: Sections 2 $\to$ 3 and Sections 3 $\to$ 5–6 -/

section Bridges

/-- Any point specialization of `opSFour K` lifts to `phiYOp K` on
`![-1, z 0, z 1, -1, z 2, z 3, -1]` by Lemma 2.1 (`mapsPoint_phiYOp_reduced`). -/
theorem mapsPoint_phiYOp_of_opSFour {K L : Type*} [Field K] [Field L] [Algebra K L]
    {z z' : Fin 4 → L} (hz0 : z 0 ≠ 0) (hz3 : z 3 ≠ 0) (hden : 1 + z 0 + z 3 ≠ 0)
    (hS : MapsPoint (opSFour K) z z') :
    MapsPoint (phiYOp K) ![-1, z 0, z 1, -1, z 2, z 3, -1]
      ![-1, z' 0, z' 1, -1, z' 2, z' 3, -1] := by
  have heq : z' = ![-(z 0 * z 2 * z 3) / (1 + z 0 + z 3), -(1 + z 0 + z 3) / z 0,
      -(1 + z 0 + z 3) / z 3, -(z 0 * z 1 * z 3) / (1 + z 0 + z 3)] :=
    hS.unique (mapsPoint_opSFour (K := K) hz0 hz3 hden)
  subst heq
  exact mapsPoint_phiYOp_reduced hz0 hz3 hden

/-- Any point specialization of `(opSFour K)⁻¹` lifts to `psiYOp K` on
`![-1, z 0, z 1, -1, z 2, z 3, -1]` by Lemma 2.1 (`mapsPoint_psiYOp_reduced`). -/
theorem mapsPoint_psiYOp_of_opSFour_inv {K L : Type*} [Field K] [Field L] [Algebra K L]
    {z z' : Fin 4 → L} (hz1 : z 1 ≠ 0) (hz2 : z 2 ≠ 0) (hden : z 1 + z 2 + z 1 * z 2 ≠ 0)
    (hS : MapsPoint (opSFour K)⁻¹ z z') :
    MapsPoint (psiYOp K) ![-1, z 0, z 1, -1, z 2, z 3, -1]
      ![-1, z' 0, z' 1, -1, z' 2, z' 3, -1] := by
  have heq : z' = ![-z 2 / (z 1 + z 2 + z 1 * z 2), -((z 1 + z 2 + z 1 * z 2) * z 3),
      -(z 0 * (z 1 + z 2 + z 1 * z 2)), -z 1 / (z 1 + z 2 + z 1 * z 2)] :=
    hS.unique (mapsPoint_opSFour_inv (K := K) hden)
  subst heq
  convert mapsPoint_psiYOp_reduced (K := K) hz1 hz2 hden using 1
  ext a; fin_cases a
  · rfl
  · rfl
  · dsimp; ring
  · rfl
  · dsimp; ring
  · rfl
  · rfl

/-- Point specialization of `opS K 2 0` coincides with `opSFour K` under `Fin (2 * 2) ≃ Fin 4`. -/
theorem mapsPoint_opS_two_zero_iff (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (u v : Fin 4 → L) :
    MapsPoint (opS K 2 0) (u : Fin (2 * 2) → L) (v : Fin (2 * 2) → L) ↔
      MapsPoint (opSFour K) u v := by
  have hc (a : Fin 4) : (opS K 2 0).coord a = (opSFour K).coord a := by
    rcases opSFour_coord K with ⟨s0, s1, s2, s3⟩
    rcases opS_coord K (n := 2) 0 with ⟨t0, t1, t2, t3⟩
    have hb (k : Fin 4) : blockFourEmb (n := 2) 0 k = k := by
      fin_cases k <;> exact Fin.ext (by rw [blockFourEmb_val]; rfl)
    simp only [hb] at t0 t1 t2 t3
    fin_cases a
    · exact t0.trans s0.symm
    · exact t1.trans s1.symm
    · exact t2.trans s2.symm
    · exact t3.trans s3.symm
  simp only [mapsPoint_def, hc]

/-- Reciprocal-pair embedding `Fin n → L` into `Fin (2 * n) → L` sending `2m ↦ t m` and
`2m + 1 ↦ (t m)⁻¹` (`Section 5`, line 667). -/
def invPairVec {L : Type*} [Field L] {n : ℕ} (t : Fin n → L) : Fin (2 * n) → L :=
  fun k ↦ if k.1 % 2 = 0 then t ⟨k.1 / 2, by omega⟩ else (t ⟨k.1 / 2, by omega⟩)⁻¹

/-- Value of `invPairVec t` at even coordinate `2 * m`. -/
@[simp] theorem invPairVec_even {L : Type*} [Field L] {n : ℕ} (t : Fin n → L) (m : ℕ)
    (hm : 2 * m < 2 * n) : invPairVec t ⟨2 * m, hm⟩ = t ⟨m, by omega⟩ := by
  dsimp only [invPairVec]
  split_ifs with h
  · congr 1; exact Fin.ext (by dsimp; omega)
  · omega

/-- Value of `invPairVec t` at odd coordinate `2 * m + 1`. -/
@[simp] theorem invPairVec_odd {L : Type*} [Field L] {n : ℕ} (t : Fin n → L) (m : ℕ)
    (hm : 2 * m + 1 < 2 * n) : invPairVec t ⟨2 * m + 1, hm⟩ = (t ⟨m, by omega⟩)⁻¹ := by
  dsimp only [invPairVec]
  split_ifs with h
  · omega
  · congr 2; exact Fin.ext (by dsimp; omega)

/-- Explicit 4-tuple form of `invPairVec t` for `n = 2`. -/
theorem invPairVec_two {L : Type*} [Field L] (t : Fin 2 → L) :
    invPairVec t = ![t 0, (t 0)⁻¹, t 1, (t 1)⁻¹] := by
  ext a; fin_cases a
  · exact invPairVec_even t 0 (by decide)
  · exact invPairVec_odd t 0 (by decide)
  · exact invPairVec_even t 1 (by decide)
  · exact invPairVec_odd t 1 (by decide)

/-- Invariance of the reciprocal-pair subspace under `opSFour K` (`Section 5`, lines 667–674):
$S(z_1, z_1^{-1}, z_3, z_3^{-1}) = (\zeta_1, \zeta_1^{-1}, \zeta_3, \zeta_3^{-1})$ with
$\zeta_1 = -z_1 z_3 / (1 + z_3 + z_1 z_3)$ and $\zeta_3 = -(1 + z_3 + z_1 z_3)$. -/
theorem mapsPoint_opSFour_invPair {K L : Type*} [Field K] [Field L] [Algebra K L]
    {z₁ z₃ : L} (hz₁ : z₁ ≠ 0) (hz₃ : z₃ ≠ 0) (hd : 1 + z₃ + z₁ * z₃ ≠ 0) :
    let ζ₁ : L := -(z₁ * z₃) / (1 + z₃ + z₁ * z₃)
    let ζ₃ : L := -(1 + z₃ + z₁ * z₃)
    MapsPoint (opSFour K) ![z₁, z₁⁻¹, z₃, z₃⁻¹] ![ζ₁, ζ₁⁻¹, ζ₃, ζ₃⁻¹] := by
  intro ζ₁ ζ₃
  have hz₃_inv : z₃⁻¹ ≠ 0 := inv_ne_zero hz₃
  suffices hmain : ∀ d : L, d ≠ 0 → d = 1 + z₃ + z₁ * z₃ →
      MapsPoint (opSFour K) ![z₁, z₁⁻¹, z₃, z₃⁻¹]
        ![-(z₁ * z₃) / d, (-(z₁ * z₃) / d)⁻¹, -d, (-d)⁻¹] by
    exact hmain (1 + z₃ + z₁ * z₃) hd rfl
  intro d hd_ne hd_eq
  have hdenEq : (1 : L) + z₁ + z₃⁻¹ = d / z₃ := by rw [hd_eq]; field_simp [hz₃]; ring
  have hden : (1 : L) + z₁ + z₃⁻¹ ≠ 0 := by rw [hdenEq]; exact div_ne_zero hd_ne hz₃
  convert mapsPoint_opSFour (K := K) (u := ![z₁, z₁⁻¹, z₃, z₃⁻¹]) hz₁ hz₃_inv hden using 1
  ext a; fin_cases a <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
       Matrix.cons_val_one, Matrix.cons_val]
     rw [hdenEq]; field_simp [hz₁, hz₃, hd_ne])

/-- Invariance of the reciprocal-pair subspace under `(opSFour K)⁻¹`: `(opSFour K)⁻¹` agrees with
`opSFour K` on `(z₁, z₁⁻¹, z₃, z₃⁻¹)`. -/
theorem mapsPoint_opSFour_inv_invPair {K L : Type*} [Field K] [Field L] [Algebra K L]
    {z₁ z₃ : L} (hz₁ : z₁ ≠ 0) (hz₃ : z₃ ≠ 0) (hd : 1 + z₃ + z₁ * z₃ ≠ 0) :
    let ζ₁ : L := -(z₁ * z₃) / (1 + z₃ + z₁ * z₃)
    let ζ₃ : L := -(1 + z₃ + z₁ * z₃)
    MapsPoint (opSFour K)⁻¹ ![z₁, z₁⁻¹, z₃, z₃⁻¹] ![ζ₁, ζ₁⁻¹, ζ₃, ζ₃⁻¹] := by
  intro ζ₁ ζ₃
  suffices hmain : ∀ d : L, d ≠ 0 → d = 1 + z₃ + z₁ * z₃ →
      MapsPoint (opSFour K)⁻¹ ![z₁, z₁⁻¹, z₃, z₃⁻¹]
        ![-(z₁ * z₃) / d, (-(z₁ * z₃) / d)⁻¹, -d, (-d)⁻¹] by
    exact hmain (1 + z₃ + z₁ * z₃) hd rfl
  intro d hd_ne hd_eq
  have hdenEq : z₁⁻¹ + z₃ + z₁⁻¹ * z₃ = d / z₁ := by rw [hd_eq]; field_simp [hz₁]; ring
  have hden : z₁⁻¹ + z₃ + z₁⁻¹ * z₃ ≠ 0 := by rw [hdenEq]; exact div_ne_zero hd_ne hz₁
  convert mapsPoint_opSFour_inv (K := K) (u := ![z₁, z₁⁻¹, z₃, z₃⁻¹]) hden using 1
  ext a; fin_cases a <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
       Matrix.cons_val_one, Matrix.cons_val]
     rw [hdenEq]; field_simp [hz₁, hz₃, hd_ne])

/-- `opSFour K` acts as an involution on the reciprocal-pair subspace (`Section 5`, line 675):
$S^2(z_1, z_1^{-1}, z_3, z_3^{-1}) = (z_1, z_1^{-1}, z_3, z_3^{-1})$. -/
theorem mapsPoint_opSFour_sq_invPair {K L : Type*} [Field K] [Field L] [Algebra K L]
    {z₁ z₃ : L} (hz₁ : z₁ ≠ 0) (hz₃ : z₃ ≠ 0) (hd : 1 + z₃ + z₁ * z₃ ≠ 0) :
    MapsPoint (opSFour K * opSFour K) ![z₁, z₁⁻¹, z₃, z₃⁻¹] ![z₁, z₁⁻¹, z₃, z₃⁻¹] := by
  suffices hmain : ∀ d : L, d ≠ 0 → d = 1 + z₃ + z₁ * z₃ →
      MapsPoint (opSFour K * opSFour K) ![z₁, z₁⁻¹, z₃, z₃⁻¹] ![z₁, z₁⁻¹, z₃, z₃⁻¹] by
    exact hmain (1 + z₃ + z₁ * z₃) hd rfl
  intro d hd_ne hd_eq
  let ζ₁ : L := -(z₁ * z₃) / d
  let ζ₃ : L := -d
  have hζ₁ : ζ₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hz₁ hz₃)) hd_ne
  have hζ₃ : ζ₃ ≠ 0 := neg_ne_zero.mpr hd_ne
  have hdenEq : 1 + ζ₃ + ζ₁ * ζ₃ = -z₃ := by dsimp [ζ₁, ζ₃]; field_simp [hd_ne]; rw [hd_eq]; ring
  have hden₂ : 1 + ζ₃ + ζ₁ * ζ₃ ≠ 0 := by rw [hdenEq]; exact neg_ne_zero.mpr hz₃
  have hstep1 : MapsPoint (opSFour K) ![z₁, z₁⁻¹, z₃, z₃⁻¹] ![ζ₁, ζ₁⁻¹, ζ₃, ζ₃⁻¹] := by
    simpa [ζ₁, ζ₃, hd_eq] using mapsPoint_opSFour_invPair (K := K) hz₁ hz₃ hd
  have hstep2 := mapsPoint_opSFour_invPair (K := K) hζ₁ hζ₃ hden₂
  have hback : ![-(ζ₁ * ζ₃) / (1 + ζ₃ + ζ₁ * ζ₃), (-(ζ₁ * ζ₃) / (1 + ζ₃ + ζ₁ * ζ₃))⁻¹,
      -(1 + ζ₃ + ζ₁ * ζ₃), (-(1 + ζ₃ + ζ₁ * ζ₃))⁻¹] = ![z₁, z₁⁻¹, z₃, z₃⁻¹] := by
    rw [hdenEq]
    ext a; fin_cases a
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; dsimp [ζ₁, ζ₃]
      field_simp [hz₁, hz₃, hd_ne]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val]; dsimp [ζ₁, ζ₃]
      field_simp [hz₁, hz₃, hd_ne]
    · simp only [Fin.reduceFinMk, Matrix.cons_val]; ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val]; field_simp [hz₃]
  have hstep2' : MapsPoint (opSFour K) ![ζ₁, ζ₁⁻¹, ζ₃, ζ₃⁻¹] ![z₁, z₁⁻¹, z₃, z₃⁻¹] := by
    convert hstep2 using 1; exact hback.symm
  exact hstep2'.mul hstep1

/-- General-$n$ bridge (`Section 5`, lines 678–684): `opS K n i` acts on `invPairVec t` as
`invPairVec` of the `opR K n i` image whenever all entries of `t` are nonzero. -/
theorem mapsPoint_opS_invPair {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (i : Fin (n - 1)) {t t' : Fin n → L} (ht : ∀ m : Fin n, t m ≠ 0)
    (hR : MapsPoint (opR K n i) t t') :
    MapsPoint (opS K n i) (invPairVec t) (invPairVec t') := by
  let a : Fin n := ⟨i.1, by omega⟩
  let b : Fin n := ⟨i.1 + 1, by omega⟩
  have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
  have hd : 1 + t b + t a * t b ≠ 0 := by
    rw [mapsPoint_def] at hR
    have hev : EvalAt t ((opR K n i).coord a) (t' a) := hR a
    let Q : MvPolynomial (Fin n) K :=
      1 + MvPolynomial.X b + MvPolynomial.X a * MvPolynomial.X b
    let P : MvPolynomial (Fin n) K := -(MvPolynomial.X a * MvPolynomial.X b)
    have hQ_eq : Q = MvPolynomial.rename (Subtype.val : {k : Fin n // k ≠ b} → Fin n)
        ((1 : MvPolynomial {k : Fin n // k ≠ b} K) + MvPolynomial.X ⟨a, hab⟩) *
        MvPolynomial.X b + MvPolynomial.rename (Subtype.val : {k : Fin n // k ≠ b} → Fin n) 1 := by
      simp only [Q, map_add, map_one, MvPolynomial.rename_X]; ring
    have hev' : EvalAt t
        (algebraMap (MvPolynomial (Fin n) K) (RatFun K n) P /
          algebraMap (MvPolynomial (Fin n) K) (RatFun K n) Q) (t' a) := by
      convert hev using 1
      rw [opR_coord_left]
      simp only [P, Q, map_neg, map_mul, map_add, map_one, MvPolynomial.fractionRingX_apply,
        rfX_def, a, b]
    have hA_nz : (1 : MvPolynomial {k : Fin n // k ≠ b} K) + MvPolynomial.X ⟨a, hab⟩ ≠ 0 := by
      intro h0
      have h1 := congrArg (MvPolynomial.aeval (0 : {k : Fin n // k ≠ b} → K)) h0
      simp at h1
    let u₀ : RatFun K 1 := rfX K 1 0
    have hu0_ne : u₀ ≠ 0 := rfX_ne_zero K 1 0
    have hu1_ne : 1 + u₀ ≠ 0 := by simpa [add_comm] using rfX_add_one_ne_zero K 0
    let w : Fin n → RatFun K 1 := fun k ↦ if k = a then u₀ else -(1 + u₀)⁻¹
    have hQw : MvPolynomial.aeval w Q = 0 := by
      simp only [Q, map_add, map_one, map_mul, MvPolynomial.aeval_X, w, hab.symm, ↓reduceIte]
      field_simp [hu1_ne]; ring
    have hPw : MvPolynomial.aeval w P ≠ 0 := by
      simp only [P, map_neg, map_mul, MvPolynomial.aeval_X, w, hab.symm, ↓reduceIte]
      exact neg_ne_zero.mpr (mul_ne_zero hu0_ne (neg_ne_zero.mpr (inv_ne_zero hu1_ne)))
    have hden' := hev'.aeval_linear_denom_ne_zero _ _ P Q hA_nz
      (IsUnit.isRelPrime_left isUnit_one) hQ_eq w hQw hPw
    simpa [Q, a, b] using hden'
  have ht' : MapsPoint (opR K n i) t fun k : Fin n ↦
      if k.1 = i.1 then -(t a * t b) / (1 + t b + t a * t b)
      else if k.1 = i.1 + 1 then -(1 + t b + t a * t b) else t k :=
    mapsPoint_opR K n i t hd
  have ht'_eq := hR.unique ht'
  have ha0 : blockFourEmb i 0 = ⟨2 * i.1, by omega⟩ := Fin.ext (by simp)
  have ha1 : blockFourEmb i 1 = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by simp)
  have ha2 : blockFourEmb i 2 = ⟨2 * (i.1 + 1), by omega⟩ := Fin.ext (by simp; omega)
  have ha3 : blockFourEmb i 3 = ⟨2 * (i.1 + 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
  have hta : t' a = -(t a * t b) / (1 + t b + t a * t b) := by
    rw [ht'_eq]; simp [a]
  have htb : t' b = -(1 + t b + t a * t b) := by
    rw [ht'_eq]; dsimp only [b]; simp
  have hto {m : Fin n} (hm1 : m.1 ≠ i.1) (hm2 : m.1 ≠ i.1 + 1) : t' m = t m := by
    rw [ht'_eq]; simp [hm1, hm2]
  have hev_a : invPairVec t (blockFourEmb i 0) = t a := by rw [ha0, invPairVec_even]
  have ho_a : invPairVec t (blockFourEmb i 1) = (t a)⁻¹ := by rw [ha1, invPairVec_odd]
  have hev_b : invPairVec t (blockFourEmb i 2) = t b := by rw [ha2, invPairVec_even]
  have ho_b : invPairVec t (blockFourEmb i 3) = (t b)⁻¹ := by rw [ha3, invPairVec_odd]
  have hb_eq : (1 : L) + t a + (t b)⁻¹ = (1 + t b + t a * t b) / t b := by
    field_simp [ht b]; ring
  have hb_ne : (1 : L) + invPairVec t (blockFourEmb i 0) + invPairVec t (blockFourEmb i 3) ≠ 0 := by
    rw [hev_a, ho_b, hb_eq]; exact div_ne_zero hd (ht b)
  refine mapsPoint_opS i (by rw [hev_a]; exact ht a)
    (by rw [ho_b]; exact inv_ne_zero (ht b)) hb_ne ?_ ?_ ?_ ?_ ?_
  · simp only [ha0, ha2, ha3, invPairVec_even, invPairVec_odd]
    change t' a = -(t a * t b * (t b)⁻¹) / (1 + t a + (t b)⁻¹)
    rw [hta, hb_eq]; field_simp [ht a, ht b, hd]
  · simp only [ha1, ha0, ha3, invPairVec_even, invPairVec_odd]
    change (t' a)⁻¹ = -(1 + t a + (t b)⁻¹) / t a
    rw [hta, hb_eq]; field_simp [ht a, ht b, hd]
  · simp only [ha2, ha0, ha3, invPairVec_even, invPairVec_odd]
    change t' b = -(1 + t a + (t b)⁻¹) / (t b)⁻¹
    rw [htb, hb_eq]; field_simp [ht b]
  · simp only [ha3, ha0, ha1, invPairVec_even, invPairVec_odd]
    change (t' b)⁻¹ = -(t a * (t a)⁻¹ * (t b)⁻¹) / (1 + t a + (t b)⁻¹)
    rw [htb, hb_eq]; field_simp [ht a, ht b, hd]
  · intro k hk
    have hhalf1 : k.1 / 2 ≠ i.1 := by omega
    have hhalf2 : k.1 / 2 ≠ i.1 + 1 := by omega
    have hm := hto (m := ⟨k.1 / 2, by omega⟩) hhalf1 hhalf2
    dsimp only [invPairVec]
    split_ifs <;> simp [hm]

/-- General-$n$ bridge (`Section 6`, lines 761–771): `opT K n i` acts on `invPairVec t` as
`invPairVec` of the `opV K n i` image. -/
theorem mapsPoint_opT_invPair {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (i : Fin (n - 1)) {t t' : Fin n → L} (hV : MapsPoint (opV K n i) t t') :
    MapsPoint (opT K n i) (invPairVec t) (invPairVec t') := by
  have ht'_eq := hV.unique (mapsPoint_opV K n i t)
  let a : Fin n := ⟨i.1, by omega⟩
  let b : Fin n := ⟨i.1 + 1, by omega⟩
  have ha0 : blockFourEmb i 0 = ⟨2 * i.1, by omega⟩ := Fin.ext (by simp)
  have ha1 : blockFourEmb i 1 = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by simp)
  have ha2 : blockFourEmb i 2 = ⟨2 * (i.1 + 1), by omega⟩ := Fin.ext (by simp; omega)
  have ha3 : blockFourEmb i 3 = ⟨2 * (i.1 + 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
  have hta : t' a = t b := by
    rw [ht'_eq]; exact congrArg t (Equiv.swap_apply_left a b)
  have htb : t' b = t a := by
    rw [ht'_eq]; exact congrArg t (Equiv.swap_apply_right a b)
  refine mapsPoint_opT i ?_ ?_ ?_ ?_ ?_
  · rw [ha0, ha2, invPairVec_even, invPairVec_even]; exact hta
  · rw [ha1, ha3, invPairVec_odd, invPairVec_odd]; exact congrArg Inv.inv hta
  · rw [ha2, ha0, invPairVec_even, invPairVec_even]; exact htb
  · rw [ha3, ha1, invPairVec_odd, invPairVec_odd]; exact congrArg Inv.inv htb
  · intro k hk
    let m : Fin n := ⟨k.1 / 2, by omega⟩
    have hm1 : m ≠ a := Fin.ne_of_val_ne (by dsimp [m, a]; omega)
    have hm2 : m ≠ b := Fin.ne_of_val_ne (by dsimp [m, b]; omega)
    have hsw : Equiv.swap a b m = m := Equiv.swap_apply_of_ne_of_ne hm1 hm2
    have htm : t' m = t m := by rw [ht'_eq]; exact congrArg t hsw
    dsimp only [invPairVec]
    split_ifs <;> [exact htm; exact congrArg Inv.inv htm]

end Bridges

end Papers.arxiv_2408_12684
