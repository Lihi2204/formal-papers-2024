module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08494.OSNAPSpectral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Block-OSNAP Conditional Tropp Spectral Bound and Combined Spectral Tail

Completes the spectral-error branch of the block-OSNAP projection-cost preservation proof
(`OSNAPPCP.lean`, Lemma 3.5(3)):

1. **Conditional-on-hash Tropp spectral bound** (`osnap_cond_spectral_tail`): on any hash `h` with
   bounded bucket loads and bounded variance sum `∑_t V_t(h_t)`, `‖Zᵀ (Sᵀ S - 1) Z‖_op < ε / 12`
   with conditional probability at least `1 - δ / 8` over the Rademacher signs `σ`.
2. **Combined Branch-A spectral tail** (`osnap_spectral_tail`): unconditioned over `(h, σ)`,
   `P(‖Zᵀ (Sᵀ S - 1) Z‖_op ≥ ε / 12) ≤ δ / 2`.

## Main results

- `Papers.arxiv_2408_08494.osnap_cond_spectral_tail`: conditional-on-hash Tropp bound.
- `Papers.arxiv_2408_08494.osnap_spectral_tail`: unconditional Branch-A spectral tail `≤ δ / 2`.
-/

open MeasureTheory ProbabilityTheory Matrix Matrix.OrderedSVD
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2408_08494

public section

/-- Compressing `bucketRowMat Z h r` to its fiber `{i // h i = r}` preserves `bucketVarMat`
identically (zero rows contribute zero to `bucketVarMat`). -/
private lemma bucketVarMat_compress_eq {n m b : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (h : Fin n → Fin b) (r : Fin b) :
    let S := { i : Fin n // h i = r }
    let e := Fintype.equivFin S
    let B : Matrix (Fin (Fintype.card S)) (Fin m) ℝ := Matrix.of fun a c ↦ Z (e.symm a).1 c
    bucketVarMat B = bucketVarMat (bucketRowMat Z h r) := by
  intro S e B
  have hH1 := (bucketVarMat_posSemidef B).isHermitian
  have hH2 := (bucketVarMat_posSemidef (bucketRowMat Z h r)).isHermitian
  have hq : ∀ v : Fin m → ℝ, v ⬝ᵥ bucketVarMat B *ᵥ v =
      v ⬝ᵥ bucketVarMat (bucketRowMat Z h r) *ᵥ v := by
    intro v
    rw [bucketVarMat_quadratic_eq, bucketVarMat_quadratic_eq]
    have hsplit : ∑ i : Fin n, ∑ j : Fin n,
          (if i = j then (0 : ℝ)
           else (∑ c : Fin m, bucketRowMat Z h r j c ^ 2) *
                  (∑ c : Fin m, bucketRowMat Z h r i c * v c) ^ 2 +
                (∑ c : Fin m, bucketRowMat Z h r i c * bucketRowMat Z h r j c) *
                  (∑ c : Fin m, bucketRowMat Z h r i c * v c) *
                  (∑ c : Fin m, bucketRowMat Z h r j c * v c)) =
        ∑ i : S, ∑ j : S,
          if i = j then 0
          else (∑ c : Fin m, Z j.1 c ^ 2) * (∑ c : Fin m, Z i.1 c * v c) ^ 2 +
            (∑ c : Fin m, Z i.1 c * Z j.1 c) * (∑ c : Fin m, Z i.1 c * v c) *
              (∑ c : Fin m, Z j.1 c * v c) := by
      let g : Fin n → Fin n → ℝ := fun i j ↦
        if i = j then 0
        else (∑ c : Fin m, Z j c ^ 2) * (∑ c : Fin m, Z i c * v c) ^ 2 +
          (∑ c : Fin m, Z i c * Z j c) * (∑ c : Fin m, Z i c * v c) * (∑ c : Fin m, Z j c * v c)
      have hterm : ∀ i j : Fin n,
          (if i = j then (0 : ℝ)
           else (∑ c : Fin m, bucketRowMat Z h r j c ^ 2) *
                  (∑ c : Fin m, bucketRowMat Z h r i c * v c) ^ 2 +
                (∑ c : Fin m, bucketRowMat Z h r i c * bucketRowMat Z h r j c) *
                  (∑ c : Fin m, bucketRowMat Z h r i c * v c) *
                  (∑ c : Fin m, bucketRowMat Z h r j c * v c)) =
          if h i = r then (if h j = r then g i j else 0) else 0 := by
        intro i j
        by_cases hi : h i = r
        · by_cases hj : h j = r
          · simp [hi, hj, g, bucketRowMat_apply]
          · simp [hi, hj, bucketRowMat_apply]
        · simp [hi, bucketRowMat_apply]
      simp_rw [hterm]
      calc (∑ i : Fin n, ∑ j : Fin n, if h i = r then (if h j = r then g i j else 0) else 0)
          = ∑ i : Fin n, if h i = r then ∑ j : Fin n, if h j = r then g i j else 0 else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by by_cases hi : h i = r <;> simp [hi]
        _ = ∑ i : S, ∑ j : Fin n, if h j = r then g i.1 j else 0 :=
            (sum_subtype_eq_sum_ite (fun i ↦ h i = r)
              (fun i ↦ ∑ j : Fin n, if h j = r then g i j else 0)).symm
        _ = ∑ i : S, ∑ j : S, g i.1 j.1 :=
            Finset.sum_congr rfl fun i _ ↦ (sum_subtype_eq_sum_ite (fun j ↦ h j = r) (g i.1)).symm
        _ = ∑ i : S, ∑ j : S,
              if i = j then 0
              else (∑ c : Fin m, Z j.1 c ^ 2) * (∑ c : Fin m, Z i.1 c * v c) ^ 2 +
                (∑ c : Fin m, Z i.1 c * Z j.1 c) * (∑ c : Fin m, Z i.1 c * v c) *
                  (∑ c : Fin m, Z j.1 c * v c) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [g, Subtype.coe_inj]
    rw [hsplit]
    rw [Fintype.sum_equiv e.symm _ (fun i : S ↦ ∑ j : S,
      if i = j then 0
      else (∑ c : Fin m, Z j.1 c ^ 2) * (∑ c : Fin m, Z i.1 c * v c) ^ 2 +
        (∑ c : Fin m, Z i.1 c * Z j.1 c) * (∑ c : Fin m, Z i.1 c * v c) *
          (∑ c : Fin m, Z j.1 c * v c))]
    intro a
    rw [Fintype.sum_equiv e.symm _ (fun j : S ↦
      if e.symm a = j then 0
      else (∑ c : Fin m, Z j.1 c ^ 2) * (∑ c : Fin m, Z (e.symm a).1 c * v c) ^ 2 +
        (∑ c : Fin m, Z (e.symm a).1 c * Z j.1 c) * (∑ c : Fin m, Z (e.symm a).1 c * v c) *
          (∑ c : Fin m, Z j.1 c * v c))]
    intro b'
    by_cases hab : a = b'
    · subst hab; simp
    · have hne : e.symm a ≠ e.symm b' := fun hEq ↦ hab (e.symm.injective hEq)
      simp [hab, hne, B]
  ext i j
  let M := bucketVarMat B - bucketVarMat (bucketRowMat Z h r)
  have hM_sym : Mᵀ = M := by
    have h1 : (bucketVarMat B)ᵀ = bucketVarMat B := by
      simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hH1.eq
    have h2 : (bucketVarMat (bucketRowMat Z h r))ᵀ = bucketVarMat (bucketRowMat Z h r) := by
      simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hH2.eq
    simp [M, Matrix.transpose_sub, h1, h2]
  have hMq : ∀ v : Fin m → ℝ, v ⬝ᵥ M *ᵥ v = 0 := fun v ↦ by
    simp only [M, Matrix.sub_mulVec, dotProduct_sub, hq v, sub_self]
  let ei : Fin m → ℝ := Pi.single i 1
  let ej : Fin m → ℝ := Pi.single j 1
  have hpol := hMq (ei + ej)
  have h1 := hMq ei
  have h2 := hMq ej
  have heval : ∀ a b' : Fin m, (Pi.single a (1 : ℝ)) ⬝ᵥ M *ᵥ (Pi.single b' (1 : ℝ)) = M a b' := by
    intro a b'
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hexp : (ei + ej) ⬝ᵥ M *ᵥ (ei + ej) = M i i + M i j + M j i + M j j := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, heval, heval, heval,
      heval]
    ring
  have hMji : M j i = M i j := by
    have := congrFun (congrFun hM_sym i) j
    simpa [Matrix.transpose_apply] using this
  rw [heval] at h1 h2
  rw [hexp, h1, h2, hMji] at hpol
  have hMij : M i j = 0 := by linarith
  simp only [M, Matrix.sub_apply] at hMij
  linarith

/-- **Conditional-on-hash Tropp spectral bound**: for a fixed good hash `h : Fin s → Fin n → Fin b`,
with conditional probability at least `1 - δ / 8` over `σ : Fin s → Fin n → Bool`,
`spectralOpNorm (Zᵀ * (Sᵀ * S - 1) * Z) < ε / 12`. -/
theorem osnap_cond_spectral_tail {n m s b k : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    {Z : Matrix (Fin n) (Fin m) ℝ} (hZ_op : spectralOpNorm Z ≤ 1)
    {ε δ L Vmax : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ)
    (hL_ge : 500 ≤ L) (hVmax_nn : 0 ≤ Vmax)
    (hs_ge : 5000 * L * Real.log (12 * (k : ℝ) / δ) / ε ≤ (s : ℝ))
    (hV_ratio : 8 * (1 / (10 * L)) ^ 2 * Vmax ≤ (s : ℝ) * (1 / (10 * L)) * (ε / 12) / 30)
    (h : Fin s → Fin n → Fin b)
    (hload : ∀ t r, bucketLoad Z (h t) r ≤ L)
    (hV_op : spectralOpNorm (∑ t : Fin s, blockVarMat Z (h t)) ≤ Vmax)
    (hV_tr : (∑ t : Fin s, blockVarMat Z (h t)).trace ≤ 3 * (k : ℝ) * Vmax) :
    ((2 : ℝ) ^ (s * n))⁻¹ *
        ((@Finset.filter _ (fun σ : Fin s → Fin n → Bool ↦
          let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
          ε / 12 ≤ spectralOpNorm (Zᵀ * (Sᵀ * S - 1) * Z))
          (Classical.decPred _) Finset.univ).card : ℝ) ≤
      δ / 8 := by
  classical
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hL_pos : 0 < L := by linarith
  have h1Z := posSemidef_one_sub_gram_of_opNorm_le_one hZ_op
  let η : ℝ := 1 / (10 * L)
  have hη_pos : 0 < η := by positivity
  have hη_le : |η| ≤ 1 / 8 := by rw [abs_of_pos hη_pos]; dsimp [η]; rw [div_le_iff₀] <;> linarith
  let θ : ℝ := (s : ℝ) * η
  have hθ_pos : 0 < θ := by positivity
  let idx : Fin (s * b) → Fin s × Fin b := finProdFinEquiv.symm
  let Fiber : Fin (s * b) → Type := fun q ↦ { i : Fin n // h (idx q).1 i = (idx q).2 }
  let eF : ∀ q, Fiber q ≃ Fin (Fintype.card (Fiber q)) := fun q ↦ Fintype.equivFin (Fiber q)
  let Bq : ∀ q, Matrix (Fin (Fintype.card (Fiber q))) (Fin m) ℝ :=
    fun q ↦ Matrix.of fun a c ↦ Z ((eF q).symm a).1 c
  let Ωq : Fin (s * b) → Type := fun q ↦ Fin (Fintype.card (Fiber q)) → Bool
  let pq : ∀ q, Ωq q → ℝ := fun q _ ↦ ((2 : ℝ) ^ Fintype.card (Fiber q))⁻¹
  have hpq_nn : ∀ q ω, 0 ≤ pq q ω := fun _ _ ↦ by positivity
  have hpq_sum : ∀ q, ∑ ω : Ωq q, pq q ω = 1 := fun q ↦ by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)
  let Φ : (Fin s → Fin n → Bool) ≃ (∀ q : Fin (s * b), Ωq q) :=
    { toFun := fun σ q a ↦ σ (idx q).1 ((eF q).symm a).1
      invFun := fun τ t i ↦
        let q := finProdFinEquiv (t, h t i)
        have hq : idx q = (t, h t i) := finProdFinEquiv.symm_apply_apply _
        τ q (eF q ⟨i, by rw [hq]⟩)
      left_inv := fun σ ↦ by
        funext t i
        dsimp only
        have hq : idx (finProdFinEquiv (t, h t i)) = (t, h t i) :=
          finProdFinEquiv.symm_apply_apply _
        have h1 := Equiv.symm_apply_apply (eF (finProdFinEquiv (t, h t i))) ⟨i, by rw [hq]⟩
        rw [h1]
        change σ (idx (finProdFinEquiv (t, h t i))).1 i = σ t i
        have ht : (idx (finProdFinEquiv (t, h t i))).1 = t := congrArg Prod.fst hq
        rw [ht]
      right_inv := fun τ ↦ by
        funext q a
        dsimp only
        set x := (eF q).symm a
        have hq_eq : finProdFinEquiv ((idx q).1, h (idx q).1 x.1) = q := by
          have hx : h (idx q).1 x.1 = (idx q).2 := x.2
          rw [hx, Prod.mk.eta]
          exact finProdFinEquiv.apply_symm_apply q
        have hcast : ∀ (q' : Fin (s * b)) (hq' : q' = q)
            (hx' : h (idx q').1 x.1 = (idx q').2),
            τ q' (eF q' ⟨x.1, hx'⟩) = τ q a := by
          rintro q' rfl hx'
          have hsub : (⟨x.1, hx'⟩ : Fiber q') = x := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
        exact hcast _ hq_eq _ }
  have hmat_eq : ∀ σ : Fin s → Fin n → Bool,
      let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
      Zᵀ * (Sᵀ * S - 1) * Z = (s : ℝ)⁻¹ • ∑ q : Fin (s * b), bucketCenteredMat (Bq q) (Φ σ q) := by
    intro σ S
    ext c₁ c₂
    have hlhs_expand :
        (Zᵀ * (Sᵀ * S - (1 : Matrix (Fin n) (Fin n) ℝ)) * Z) c₁ c₂ =
        (∑ i : Fin n, ∑ j : Fin n, (Sᵀ * S) i j * Z i c₁ * Z j c₂) -
          ∑ i : Fin n, Z i c₁ * Z i c₂ := by
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply]
      have h1 : ∀ j : Fin n,
          (∑ i : Fin n, Z i c₁ * ((Sᵀ * S) i j - if i = j then 1 else 0)) * Z j c₂ =
          (∑ i : Fin n, (Sᵀ * S) i j * Z i c₁ * Z j c₂) - Z j c₁ * Z j c₂ := by
        intro j
        simp_rw [mul_sub, Finset.sum_sub_distrib, sub_mul, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ by ring
        · rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hi; simp [hi]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      have hrw : ∀ j : Fin n,
          (∑ i : Fin n, Z i c₁ * ((∑ r : Fin (s * b), S r i * S r j) - if i = j then 1 else 0)) *
            Z j c₂ =
          (∑ i : Fin n, Z i c₁ * ((Sᵀ * S) i j - if i = j then 1 else 0)) * Z j c₂ := by
        intro j; simp [Matrix.mul_apply]
      simp_rw [hrw, h1, Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_comm
    rw [hlhs_expand]
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hbucket_sum : ∀ (t : Fin s) (r : Fin b),
        bucketCenteredMat (Bq (finProdFinEquiv (t, r))) (Φ σ (finProdFinEquiv (t, r))) c₁ c₂ =
          (∑ i : Fin n, if h t i = r then csSign (σ t i) * Z i c₁ else 0) *
            (∑ j : Fin n, if h t j = r then csSign (σ t j) * Z j c₂ else 0) -
          ∑ i : Fin n, if h t i = r then Z i c₁ * Z i c₂ else 0 := by
      intro t r
      set q := finProdFinEquiv (t, r)
      have hq : idx q = (t, r) := finProdFinEquiv.symm_apply_apply _
      have hfib : ∀ (f : Fin n → ℝ),
          ∑ a : Fin (Fintype.card (Fiber q)), f ((eF q).symm a).1 =
            ∑ i : Fin n, if h t i = r then f i else 0 := by
        intro f
        rw [Fintype.sum_equiv (eF q).symm _ (fun x : Fiber q ↦ f x.1) (fun _ ↦ rfl)]
        rw [sum_subtype_eq_sum_ite (fun i ↦ h (idx q).1 i = (idx q).2) f]
        simp only [hq]
      have h1 : ∑ a : Fin (Fintype.card (Fiber q)), csSign (Φ σ q a) * Bq q a c₁ =
          ∑ i : Fin n, if h t i = r then csSign (σ t i) * Z i c₁ else 0 := by
        have ht : (idx q).1 = t := congrArg Prod.fst hq
        simpa [Φ, Bq, ht] using hfib (fun i ↦ csSign (σ t i) * Z i c₁)
      have h2 : ∑ a : Fin (Fintype.card (Fiber q)), csSign (Φ σ q a) * Bq q a c₂ =
          ∑ i : Fin n, if h t i = r then csSign (σ t i) * Z i c₂ else 0 := by
        have ht : (idx q).1 = t := congrArg Prod.fst hq
        simpa [Φ, Bq, ht] using hfib (fun i ↦ csSign (σ t i) * Z i c₂)
      have h3 : ((Bq q)ᵀ * Bq q) c₁ c₂ = ∑ i : Fin n, if h t i = r then Z i c₁ * Z i c₂ else 0 := by
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Bq] using hfib (fun i ↦ Z i c₁ * Z i c₂)
      simp only [bucketCenteredMat_apply, h1, h2, h3]
    simp_rw [hbucket_sum]
    have hblock : ∀ t : Fin s,
        ∑ r : Fin b,
          ((∑ i : Fin n, if h t i = r then csSign (σ t i) * Z i c₁ else 0) *
            (∑ j : Fin n, if h t j = r then csSign (σ t j) * Z j c₂ else 0) -
            ∑ i : Fin n, if h t i = r then Z i c₁ * Z i c₂ else 0) =
        (∑ i : Fin n, ∑ j : Fin n,
          (if h t i = h t j then csSign (σ t i) * csSign (σ t j) else 0) * Z i c₁ * Z j c₂) -
          ∑ i : Fin n, Z i c₁ * Z i c₂ := by
      intro t
      rw [Finset.sum_sub_distrib]
      congr 1
      · simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single (h t i)]
        · by_cases hij : h t i = h t j
          · simp only [↓reduceIte, hij.symm]; ring
          · have hji : h t j ≠ h t i := fun e ↦ hij e.symm
            simp [hij, hji]
        · intro r _ hr; simp [Ne.symm hr]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single (h t i)]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simp_rw [hblock, Finset.sum_sub_distrib]
    have hdiag_const : (s : ℝ)⁻¹ * ∑ _t : Fin s, ∑ i : Fin n, Z i c₁ * Z i c₂ =
        ∑ i : Fin n, Z i c₁ * Z i c₂ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
        inv_mul_cancel₀ hs_pos.ne', one_mul]
    rw [mul_sub, hdiag_const]
    congr 1
    dsimp only [S]
    simp_rw [osnapMatrix_transpose_mul_self (s := s) (b := b) (n := n)
      (fun t i ↦ (h t i, σ t i))]
    have hswap2 : ∑ i : Fin n, ∑ j : Fin n,
          (s : ℝ)⁻¹ * (∑ t : Fin s, if h t i = h t j then csSign (σ t i) * csSign (σ t j) else 0) *
            Z i c₁ * Z j c₂ =
        (s : ℝ)⁻¹ * ∑ t : Fin s, ∑ i : Fin n, ∑ j : Fin n,
          (if h t i = h t j then csSign (σ t i) * csSign (σ t j) else 0) * Z i c₁ * Z j c₂ := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      calc ∑ i : Fin n, ∑ j : Fin n,
              (∑ t : Fin s, if h t i = h t j then csSign (σ t i) * csSign (σ t j) else 0) *
                (Z i c₁ * Z j c₂)
          = ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin s,
              (if h t i = h t j then csSign (σ t i) * csSign (σ t j) else 0) * (Z i c₁ * Z j c₂) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
        _ = ∑ i : Fin n, ∑ t : Fin s, ∑ j : Fin n,
              (if h t i = h t j then csSign (σ t i) * csSign (σ t j) else 0) * (Z i c₁ * Z j c₂) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ t : Fin s, ∑ i : Fin n, ∑ j : Fin n,
              (if h t i = h t j then csSign (σ t i) * csSign (σ t j) else 0) * (Z i c₁ * Z j c₂) :=
            Finset.sum_comm
    exact hswap2
  have hBq_gram : ∀ q : Fin (s * b),
      (Bq q)ᵀ * Bq q = (bucketRowMat Z (h (idx q).1) (idx q).2)ᵀ *
        bucketRowMat Z (h (idx q).1) (idx q).2 := by
    intro q
    ext c₁ c₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Bq, bucketRowMat_apply, Matrix.of_apply]
    rw [Fintype.sum_equiv (eF q).symm _ (fun x : Fiber q ↦ Z x.1 c₁ * Z x.1 c₂) (fun _ ↦ rfl)]
    rw [sum_subtype_eq_sum_ite (fun i ↦ h (idx q).1 i = (idx q).2) (fun i ↦ Z i c₁ * Z i c₂)]
    refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have hBq_le1 : ∀ q : Fin (s * b), (1 - (Bq q)ᵀ * Bq q).PosSemidef := fun q ↦ by
    rw [hBq_gram q]
    exact posSemidef_sub_trans (bucketRowMat_gram_le_gram Z (h (idx q).1) (idx q).2) h1Z
  have hBq_tr : ∀ q : Fin (s * b), ((Bq q)ᵀ * Bq q).trace ≤ L := fun q ↦ by
    rw [hBq_gram q, bucketRowMat_gram_trace]
    exact hload (idx q).1 (idx q).2
  have hsum_V : ∑ q : Fin (s * b), bucketVarMat (Bq q) = ∑ t : Fin s, blockVarMat Z (h t) := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [blockVarMat_eq_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hq : idx (finProdFinEquiv (t, r)) = (t, r) := finProdFinEquiv.symm_apply_apply _
    have hmat : bucketVarMat (Bq (finProdFinEquiv (t, r))) =
        bucketVarMat (bucketRowMat Z (h (idx (finProdFinEquiv (t, r))).1)
          (idx (finProdFinEquiv (t, r))).2) :=
      bucketVarMat_compress_eq Z (h (idx (finProdFinEquiv (t, r))).1)
        (idx (finProdFinEquiv (t, r))).2
    rw [hmat, hq]
  let Aq : Fin (s * b) → Matrix (Fin m) (Fin m) ℝ := fun q ↦ (8 * η ^ 2) • bucketVarMat (Bq q)
  have htropp_sign : ∀ sg : ℝ, |sg| = 1 →
      ∑ τ : ∀ q : Fin (s * b), Ωq q, (∏ q, pq q (τ q)) *
          (NormedSpace.exp (∑ q, (sg * η) • bucketCenteredMat (Bq q) (τ q))).trace ≤
        (NormedSpace.exp (∑ q, Aq q)).trace := by
    intro sg hsg
    have hη' : |sg * η| ≤ 1 / 8 := by rw [abs_mul, hsg, one_mul]; exact hη_le
    refine tropp_master_finite_real (s * b) Ωq pq hpq_nn hpq_sum
      (fun q ω ↦ (sg * η) • bucketCenteredMat (Bq q) ω)
      (fun q ω ↦ (bucketCenteredMat_isHermitian (Bq q) ω).smul (IsSelfAdjoint.all _))
      Aq (fun q ↦ (bucketVarMat_posSemidef (Bq q)).isHermitian.smul (IsSelfAdjoint.all _))
      (fun q ↦ ?_)
    have hcm := bucket_cond_mgf_le (Bq q) (hBq_le1 q) hη'
    have hsum_eq : ∑ ω : Ωq q, pq q ω • NormedSpace.exp ((sg * η) • bucketCenteredMat (Bq q) ω) =
        ((2 : ℝ) ^ Fintype.card (Fiber q))⁻¹ •
          ∑ ω : Ωq q, NormedSpace.exp ((sg * η) • bucketCenteredMat (Bq q) ω) := by
      simp [pq, Finset.smul_sum]
    rw [hsum_eq]
    have hc_le : 4 * (sg * η) ^ 2 * Real.exp (2 * |sg * η| * ((Bq q)ᵀ * Bq q).trace) ≤
        8 * η ^ 2 := by
      have hsg2 : sg ^ 2 = 1 := by rw [← sq_abs, hsg, one_pow]
      have h1 : (sg * η) ^ 2 = η ^ 2 := by rw [mul_pow, hsg2, one_mul]
      have h2 : |sg * η| = η := by rw [abs_mul, hsg, one_mul, abs_of_pos hη_pos]
      rw [h1, h2]
      have hexp : Real.exp (2 * η * ((Bq q)ᵀ * Bq q).trace) ≤ 2 := by
        have harg : 2 * η * ((Bq q)ᵀ * Bq q).trace ≤ 1 / 5 := by
          have := mul_le_mul_of_nonneg_left (hBq_tr q) (show 0 ≤ 2 * η by positivity)
          have h2L : 2 * η * L = 1 / 5 := by dsimp [η]; field_simp [hL_pos.ne']; ring
          linarith
        have h15 : Real.exp (1 / 5 : ℝ) ≤ 2 := by
          have hneg := Real.add_one_le_exp (-(1 / 5 : ℝ))
          rw [show (1 / 5 : ℝ) = -(-(1 / 5)) by ring, Real.exp_neg,
            inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith
        exact (Real.exp_le_exp.mpr harg).trans h15
      nlinarith [sq_nonneg η]
    have hexp_mono := posSemidef_exp_smul_le_exp_smul (bucketVarMat_posSemidef (Bq q)) hc_le
    exact posSemidef_sub_trans hcm hexp_mono
  have htr_plus := htropp_sign 1 (by norm_num)
  have htr_minus := htropp_sign (-1) (by norm_num)
  have hprod_eq : ∀ σ : Fin s → Fin n → Bool,
      (∏ q : Fin (s * b), pq q (Φ σ q)) = ((2 : ℝ) ^ (s * n))⁻¹ := by
    intro σ
    simp only [pq]
    have hcard_sum : ∑ q : Fin (s * b), Fintype.card (Fiber q) = s * n := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      calc ∑ t : Fin s, ∑ r : Fin b, Fintype.card (Fiber (finProdFinEquiv (t, r)))
          = ∑ t : Fin s, n := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have hfib_eq : ∀ r : Fin b,
                Fintype.card (Fiber (finProdFinEquiv (t, r))) =
                  (Finset.univ.filter fun i : Fin n ↦ h t i = r).card := by
              intro r
              have hq : idx (finProdFinEquiv (t, r)) = (t, r) := finProdFinEquiv.symm_apply_apply _
              simp [Fiber, hq, Fintype.card_subtype]
            simp_rw [hfib_eq]
            have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
              (t := (Finset.univ : Finset (Fin b))) (f := h t) (fun _ _ ↦ Finset.mem_univ _)
            simpa [Finset.card_univ, Fintype.card_fin] using hpart.symm
        _ = s * n := by simp
    rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, hcard_sum]
  let M : (Fin s → Fin n → Bool) → Matrix (Fin m) (Fin m) ℝ := fun σ ↦
    let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
    Zᵀ * (Sᵀ * S - 1) * Z
  have hM_herm : ∀ σ, (M σ).IsHermitian := fun σ ↦ by
    dsimp [M]
    rw [hmat_eq σ]
    have hsum : ∀ u : Finset (Fin (s * b)),
        (∑ q ∈ u, bucketCenteredMat (Bq q) (Φ σ q)).IsHermitian := by
      intro u
      induction u using Finset.induction_on with
      | empty => simp
      | insert a u ha ih =>
        rw [Finset.sum_insert ha]
        exact (bucketCenteredMat_isHermitian _ _).add ih
    exact (hsum Finset.univ).smul (IsSelfAdjoint.all _)
  have hθM : ∀ σ, θ • M σ = ∑ q : Fin (s * b), η • bucketCenteredMat (Bq q) (Φ σ q) := fun σ ↦ by
    dsimp [M]; rw [hmat_eq σ, smul_smul]
    have : θ * (s : ℝ)⁻¹ = η := by dsimp [θ]; field_simp [hs_pos.ne']
    rw [this, Finset.smul_sum]
  have hnegθM : ∀ σ, -(θ • M σ) = ∑ q : Fin (s * b), (-η) • bucketCenteredMat (Bq q) (Φ σ q) :=
    fun σ ↦ by rw [hθM σ, ← Finset.sum_neg_distrib]; simp [neg_smul]
  have hcosh_avg : ((2 : ℝ) ^ (s * n))⁻¹ * ∑ σ : Fin s → Fin n → Bool,
        ((1 / 2 : ℝ) • (NormedSpace.exp (θ • M σ) + NormedSpace.exp (-(θ • M σ))) - 1).trace ≤
      (NormedSpace.exp (∑ q : Fin (s * b), Aq q) - 1).trace := by
    have hplus' : ((2 : ℝ) ^ (s * n))⁻¹ * ∑ σ : Fin s → Fin n → Bool,
        (NormedSpace.exp (θ • M σ)).trace ≤ (NormedSpace.exp (∑ q, Aq q)).trace := by
      have h1 := htr_plus
      rw [← Fintype.sum_equiv Φ (fun σ ↦ (∏ q, pq q (Φ σ q)) *
          (NormedSpace.exp (∑ q, (1 * η) • bucketCenteredMat (Bq q) (Φ σ q))).trace) _
        (fun _ ↦ rfl)] at h1
      simp_rw [hprod_eq, one_mul, ← hθM, ← Finset.mul_sum] at h1
      exact h1
    have hminus' : ((2 : ℝ) ^ (s * n))⁻¹ * ∑ σ : Fin s → Fin n → Bool,
        (NormedSpace.exp (-(θ • M σ))).trace ≤ (NormedSpace.exp (∑ q, Aq q)).trace := by
      have h1 := htr_minus
      rw [← Fintype.sum_equiv Φ (fun σ ↦ (∏ q, pq q (Φ σ q)) *
          (NormedSpace.exp (∑ q, (-1 * η) • bucketCenteredMat (Bq q) (Φ σ q))).trace) _
        (fun _ ↦ rfl)] at h1
      simp_rw [hprod_eq, neg_one_mul, ← hnegθM, ← Finset.mul_sum] at h1
      exact h1
    have hcard2 : ((2 : ℝ) ^ (s * n))⁻¹ * ∑ _σ : Fin s → Fin n → Bool, (m : ℝ) = (m : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, ← pow_mul, mul_comm n s,
        Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
    simp_rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib, mul_sub, hcard2]
    linarith
  let cV : ℝ := 8 * η ^ 2 * Vmax
  have hcV_nn : 0 ≤ cV := by positivity
  have hsumA_eq : ∑ q : Fin (s * b), Aq q = (8 * η ^ 2) • ∑ t : Fin s, blockVarMat Z (h t) := by
    simp_rw [Aq, ← Finset.smul_sum, hsum_V]
  have hVsum_psd : (∑ t : Fin s, blockVarMat Z (h t)).PosSemidef :=
    posSemidef_sum Finset.univ _ fun t _ ↦
      posSemidef_sum Finset.univ _ fun r _ ↦ bucketVarMat_posSemidef _
  have hsumA_psd : (∑ q : Fin (s * b), Aq q).PosSemidef := by
    rw [hsumA_eq]; exact hVsum_psd.smul (by positivity)
  have hsumA_le : (cV • (1 : Matrix (Fin m) (Fin m) ℝ) - ∑ q : Fin (s * b), Aq q).PosSemidef := by
    rw [hsumA_eq]
    have h1 := (posSemidef_le_opNorm_smul_one hVsum_psd hV_op).smul
      (show 0 ≤ 8 * η ^ 2 by positivity)
    simpa [cV, smul_sub, smul_smul] using h1
  have hrhs_le : (NormedSpace.exp (∑ q : Fin (s * b), Aq q) - 1).trace ≤
      Real.exp cV * (3 * (k : ℝ) * cV) := by
    have h1 := exp_sub_one_trace_le_of_posSemidef_le hsumA_psd hsumA_le
    have htr : (∑ q : Fin (s * b), Aq q).trace ≤ 3 * (k : ℝ) * cV := by
      rw [hsumA_eq, Matrix.trace_smul, smul_eq_mul]
      have := mul_le_mul_of_nonneg_left hV_tr (show 0 ≤ 8 * η ^ 2 by positivity)
      linarith [show 8 * η ^ 2 * (3 * (k : ℝ) * Vmax) = 3 * (k : ℝ) * cV by dsimp [cV]; ring]
    exact h1.trans (mul_le_mul_of_nonneg_left htr (Real.exp_pos _).le)
  by_cases hδ8 : 8 ≤ δ
  · have hcard_le : ((Finset.univ.filter fun σ : Fin s → Fin n → Bool ↦
        let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
        ε / 12 ≤ spectralOpNorm (Zᵀ * (Sᵀ * S - 1) * Z)).card : ℝ) ≤ (2 : ℝ) ^ (s * n) := by
      have hle := Finset.card_le_univ (Finset.univ.filter fun σ : Fin s → Fin n → Bool ↦
        let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
        ε / 12 ≤ spectralOpNorm (Zᵀ * (Sᵀ * S - 1) * Z))
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_bool, ← pow_mul, mul_comm n s] at hle
      exact_mod_cast hle
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (s * n) := by positivity
    calc ((2 : ℝ) ^ (s * n))⁻¹ * _ ≤ ((2 : ℝ) ^ (s * n))⁻¹ * (2 : ℝ) ^ (s * n) :=
          mul_le_mul_of_nonneg_left hcard_le (inv_nonneg.mpr h2pos.le)
      _ = 1 := inv_mul_cancel₀ h2pos.ne'
      _ ≤ δ / 8 := by linarith
  push Not at hδ8
  let u : ℝ := θ * (ε / 12)
  have hu_ge : 40 * Real.log (12 * (k : ℝ) / δ) ≤ u := by
    have h1 : (5000 * L * Real.log (12 * (k : ℝ) / δ) / ε) * (η * (ε / 12)) ≤ u := by
      dsimp [u, θ]
      rw [mul_assoc (s : ℝ)]
      exact mul_le_mul_of_nonneg_right hs_ge
        (mul_nonneg hη_pos.le (div_nonneg hε0.le (by norm_num : (0 : ℝ) ≤ 12)))
    have h2 : (5000 * L * Real.log (12 * (k : ℝ) / δ) / ε) * (η * (ε / 12)) =
        (500 / 12) * Real.log (12 * (k : ℝ) / δ) := by
      dsimp [η]; field_simp [hL_pos.ne', hε0.ne']; ring
    rw [h2] at h1
    have hlog_nn : 0 ≤ Real.log (12 * (k : ℝ) / δ) := by
      refine Real.log_nonneg ?_
      rw [one_le_div hδ0]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    linarith
  have hlog_ge : 1 / 3 ≤ Real.log (12 * (k : ℝ) / δ) := by
    have h12 : (3 / 2 : ℝ) ≤ 12 * (k : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have he13 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
      have hneg := Real.add_one_le_exp (-(1 / 3 : ℝ))
      rw [show (1 / 3 : ℝ) = -(-(1 / 3)) by ring, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    calc (1 / 3 : ℝ) = Real.log (Real.exp (1 / 3)) := (Real.log_exp _).symm
      _ ≤ Real.log (3 / 2) := Real.log_le_log (Real.exp_pos _) he13
      _ ≤ Real.log (12 * (k : ℝ) / δ) := Real.log_le_log (by norm_num) h12
  have hu_ge4 : 4 ≤ u := by linarith
  have hcosh_lb : Real.exp u / 4 ≤ (Real.exp u + Real.exp (-u)) / 2 - 1 := by
    have h4 : (4 : ℝ) ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hpos : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
    linarith
  let Bad := Finset.univ.filter fun σ : Fin s → Fin n → Bool ↦ ε / 12 ≤ spectralOpNorm (M σ)
  have hmarkov : (Real.exp u / 4) * (((2 : ℝ) ^ (s * n))⁻¹ * (Bad.card : ℝ)) ≤
      ((2 : ℝ) ^ (s * n))⁻¹ * ∑ σ : Fin s → Fin n → Bool,
        ((1 / 2 : ℝ) • (NormedSpace.exp (θ • M σ) + NormedSpace.exp (-(θ • M σ))) - 1).trace := by
    rw [show (Real.exp u / 4) * (((2 : ℝ) ^ (s * n))⁻¹ * (Bad.card : ℝ)) =
        ((2 : ℝ) ^ (s * n))⁻¹ * ∑ _σ ∈ Bad, (Real.exp u / 4) by
      rw [Finset.sum_const, nsmul_eq_mul]; ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ _σ ∈ Bad, (Real.exp u / 4)
        ≤ ∑ σ ∈ Bad, ((1 / 2 : ℝ) •
            (NormedSpace.exp (θ • M σ) + NormedSpace.exp (-(θ • M σ))) - 1).trace :=
          Finset.sum_le_sum fun σ hσ ↦ hcosh_lb.trans
            ((cosh_sub_one_le_trace_of_opNorm (hM_herm σ) hθ_pos.le).2 (by positivity)
              (Finset.mem_filter.mp hσ).2)
      _ ≤ ∑ σ : Fin s → Fin n → Bool, ((1 / 2 : ℝ) •
            (NormedSpace.exp (θ • M σ) + NormedSpace.exp (-(θ • M σ))) - 1).trace :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun σ _ _ ↦
            (cosh_sub_one_le_trace_of_opNorm (hM_herm σ) hθ_pos.le).1
  have hcomb : (Real.exp u / 4) * (((2 : ℝ) ^ (s * n))⁻¹ * (Bad.card : ℝ)) ≤
      Real.exp cV * (3 * (k : ℝ) * cV) := hmarkov.trans (hcosh_avg.trans hrhs_le)
  have hcV_le : cV ≤ u / 30 := hV_ratio
  have hdiv : ((2 : ℝ) ^ (s * n))⁻¹ * (Bad.card : ℝ) ≤
      12 * (k : ℝ) * (cV * Real.exp (-cV)) * Real.exp (2 * cV - u) := by
    have hpos : 0 < Real.exp u / 4 := by positivity
    have h1 := (le_div_iff₀' hpos).mpr hcomb
    refine h1.trans_eq ?_
    have hexp_eq : Real.exp cV / Real.exp u = Real.exp (-cV) * Real.exp (2 * cV - u) := by
      rw [← Real.exp_sub, ← Real.exp_add]; congr 1; ring
    calc Real.exp cV * (3 * (k : ℝ) * cV) / (Real.exp u / 4)
        = 12 * (k : ℝ) * cV * (Real.exp cV / Real.exp u) := by ring
      _ = 12 * (k : ℝ) * cV * (Real.exp (-cV) * Real.exp (2 * cV - u)) := by rw [hexp_eq]
      _ = 12 * (k : ℝ) * (cV * Real.exp (-cV)) * Real.exp (2 * cV - u) := by ring
  have hce : cV * Real.exp (-cV) ≤ 1 := by
    have h1 := Real.add_one_le_exp cV
    have h2 := mul_le_mul_of_nonneg_right (show cV ≤ Real.exp cV by linarith)
      (Real.exp_pos (-cV)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    exact h2
  have hexp_u : Real.exp (2 * cV - u) ≤ δ / (96 * (k : ℝ)) := by
    have harg : 2 * cV - u ≤ -Real.log (12 * (k : ℝ) / δ) - 3 := by linarith
    have h3 : Real.exp (-3 : ℝ) ≤ 1 / 8 := by
      have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
      have h8 : (8 : ℝ) ≤ Real.exp 3 := by norm_num at h1; linarith
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
      linarith
    calc Real.exp (2 * cV - u)
        ≤ Real.exp (-Real.log (12 * (k : ℝ) / δ) + (-3)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (δ / (12 * (k : ℝ))) * Real.exp (-3) := by
          rw [Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), inv_div]
      _ ≤ (δ / (12 * (k : ℝ))) * (1 / 8) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = δ / (96 * (k : ℝ)) := by ring
  have hfinal : 12 * (k : ℝ) * (cV * Real.exp (-cV)) * Real.exp (2 * cV - u) ≤ δ / 8 := by
    calc 12 * (k : ℝ) * (cV * Real.exp (-cV)) * Real.exp (2 * cV - u)
        ≤ 12 * (k : ℝ) * 1 * (δ / (96 * (k : ℝ))) := by gcongr
      _ = δ / 8 := by field_simp [hk_pos.ne']; ring
  exact hdiv.trans hfinal

/-! ### Combined Branch-A spectral failure probability over `(h, σ)` -/

/-- Combined Branch-A spectral failure bound: for `‖Z‖_op ≤ 1` and `‖Z‖_F² ≤ 3 k`, the fraction of
`(h, σ)` pairs with `spectralOpNorm (Zᵀ (Sᵀ S - 1) Z) ≥ ε / 12` is at most `δ / 2`. -/
theorem osnap_spectral_tail {n m s b k : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hb : 1 ≤ b)
    {Z : Matrix (Fin n) (Fin m) ℝ} (hZ_op : spectralOpNorm Z ≤ 1)
    (hZ_tr : (Zᵀ * Z).trace ≤ 3 * (k : ℝ))
    {ε δ L : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ)
    (hL_ge : 500 ≤ L)
    (hL_tail : ((s * b : ℕ) : ℝ) * Real.exp (-2 * L + 8 * (3 * (k : ℝ) / (b : ℝ))) ≤ δ / 8)
    (hs_ge : 5000 * L * Real.log (12 * (k : ℝ) / δ) / ε ≤ (s : ℝ))
    (hb_ge : 5000 * (k : ℝ) / (L * ε) ≤ (b : ℝ)) :
    ((b : ℝ) ^ (s * n))⁻¹ * ∑ h : Fin s → Fin n → Fin b,
        ((2 : ℝ) ^ (s * n))⁻¹ *
          ((@Finset.filter _ (fun σ : Fin s → Fin n → Bool ↦
            let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
            ε / 12 ≤ spectralOpNorm (Zᵀ * (Sᵀ * S - 1) * Z))
            (Classical.decPred _) Finset.univ).card : ℝ) ≤
      δ / 2 := by
  classical
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hL_pos : 0 < L := by linarith
  let Vmax : ℝ := 16 * (s : ℝ) * (k : ℝ) / (b : ℝ) +
    (L + 1) * (Real.log (24 * (k : ℝ) / δ) + 2)
  by_cases hδ2 : 2 ≤ δ
  · have hinner_le1 : ∀ h : Fin s → Fin n → Fin b,
        ((2 : ℝ) ^ (s * n))⁻¹ *
          ((Finset.univ.filter fun σ : Fin s → Fin n → Bool ↦
            let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
            ε / 12 ≤ spectralOpNorm (Zᵀ * (Sᵀ * S - 1) * Z)).card : ℝ) ≤ 1 := by
      intro h
      let F := Finset.univ.filter fun σ : Fin s → Fin n → Bool ↦
        let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
        ε / 12 ≤ spectralOpNorm (Zᵀ * (Sᵀ * S - 1) * Z)
      have hle := Finset.card_le_univ F
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_bool, ← pow_mul, mul_comm n s] at hle
      have hc : (F.card : ℝ) ≤ (2 : ℝ) ^ (s * n) := by exact_mod_cast hle
      calc ((2 : ℝ) ^ (s * n))⁻¹ * (F.card : ℝ)
          ≤ ((2 : ℝ) ^ (s * n))⁻¹ * (2 : ℝ) ^ (s * n) :=
            mul_le_mul_of_nonneg_left hc (by positivity)
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
    have hcard_h : ((b : ℝ) ^ (s * n))⁻¹ * ∑ _h : Fin s → Fin n → Fin b, (1 : ℝ) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
        mul_comm n s, Nat.cast_pow]
      exact inv_mul_cancel₀ (pow_ne_zero _ hb_pos.ne')
    calc ((b : ℝ) ^ (s * n))⁻¹ * ∑ h, _
        ≤ ((b : ℝ) ^ (s * n))⁻¹ * ∑ _h : Fin s → Fin n → Fin b, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ hinner_le1 h) (by positivity)
      _ = 1 := hcard_h
      _ ≤ δ / 2 := by linarith
  push Not at hδ2
  have hlog24_pos : 0 < Real.log (24 * (k : ℝ) / δ) := by
    refine Real.log_pos ?_
    rw [one_lt_div hδ0]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hVmax_nn : 0 ≤ Vmax := by dsimp [Vmax]; positivity
  have hV_ratio : 8 * (1 / (10 * L)) ^ 2 * Vmax ≤
      (s : ℝ) * (1 / (10 * L)) * (ε / 12) / 30 := by
    have h12_ge : 1 ≤ Real.log (12 * (k : ℝ) / δ) := by
      have hge6 : (6 : ℝ) ≤ 12 * (k : ℝ) / δ := by
        rw [le_div_iff₀ hδ0]
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have he3 : Real.exp 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 6 := Real.log_le_log (Real.exp_pos 1) he3
        _ ≤ Real.log (12 * (k : ℝ) / δ) := Real.log_le_log (by norm_num) hge6
    have hlog24_le : Real.log (24 * (k : ℝ) / δ) + 2 ≤ 4 * Real.log (12 * (k : ℝ) / δ) := by
      have h24 : 24 * (k : ℝ) / δ = 2 * (12 * (k : ℝ) / δ) := by ring
      rw [h24, Real.log_mul two_ne_zero (by positivity)]
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log two_pos (by linarith)
          _ = 1 := Real.log_exp 1
      linarith
    have hterm1 : 16 * (s : ℝ) * (k : ℝ) / (b : ℝ) ≤ (16 / 5000) * (s : ℝ) * L * ε := by
      have hkb : (k : ℝ) / (b : ℝ) ≤ L * ε / 5000 := by
        rw [div_le_div_iff₀ hb_pos (by norm_num)]
        have := (div_le_iff₀ (show 0 < L * ε by positivity)).mp hb_ge
        linarith
      have hmul := mul_le_mul_of_nonneg_left hkb (show 0 ≤ 16 * (s : ℝ) by positivity)
      linarith [show 16 * (s : ℝ) * ((k : ℝ) / (b : ℝ)) = 16 * (s : ℝ) * (k : ℝ) / (b : ℝ) by ring,
        show 16 * (s : ℝ) * (L * ε / 5000) = (16 / 5000) * (s : ℝ) * L * ε by ring]
    have hterm2_tight : (L + 1) * (Real.log (24 * (k : ℝ) / δ) + 2) ≤
        (1 / 5000) * (s : ℝ) * L * ε := by
      have hL1 : L + 1 ≤ 2 * L := by linarith
      have hsε : L * Real.log (12 * (k : ℝ) / δ) ≤ (s : ℝ) * ε / 5000 := by
        have := (div_le_iff₀ hε0).mp hs_ge; linarith
      have hprod : (L + 1) * (Real.log (24 * (k : ℝ) / δ) + 2) ≤
          (2 * L) * (4 * Real.log (12 * (k : ℝ) / δ)) :=
        mul_le_mul hL1 hlog24_le (by linarith) (by positivity)
      have h1 : (2 * L) * (4 * Real.log (12 * (k : ℝ) / δ)) =
          8 * (L * Real.log (12 * (k : ℝ) / δ)) := by ring
      have h2 : 8 * ((s : ℝ) * ε / 5000) ≤ (1 / 5000) * (s : ℝ) * L * ε := by
        have : (8 : ℝ) ≤ L := by linarith
        nlinarith [show 0 ≤ (s : ℝ) * ε / 5000 by positivity]
      linarith
    have hVmax_tight : Vmax ≤ (17 / 5000) * (s : ℝ) * L * ε := by
      dsimp [Vmax]; linarith
    have hscale' := mul_le_mul_of_nonneg_left hVmax_tight
      (show 0 ≤ 8 * (1 / (10 * L)) ^ 2 by positivity)
    have hsimp' : 8 * (1 / (10 * L)) ^ 2 * ((17 / 5000) * (s : ℝ) * L * ε) =
        (136 / 50000) * ((s : ℝ) * (1 / (10 * L)) * ε) := by
      field_simp [hL_pos.ne']; ring
    have hrhs_simp : (s : ℝ) * (1 / (10 * L)) * (ε / 12) / 30 =
        (1 / 360) * ((s : ℝ) * (1 / (10 * L)) * ε) := by ring
    rw [hsimp'] at hscale'
    rw [hrhs_simp]
    nlinarith [show 0 ≤ (s : ℝ) * (1 / (10 * L)) * ε by positivity]
  let BadLoad : Finset (Fin s → Fin n → Fin b) :=
    Finset.univ.filter fun h ↦ ∃ t : Fin s, ∃ r : Fin b, L < bucketLoad Z (h t) r
  let BadOp : Finset (Fin s → Fin n → Fin b) :=
    Finset.univ.filter fun h ↦ Vmax ≤ spectralOpNorm (∑ t : Fin s, truncBlockVarMat Z L (h t))
  let BadTr : Finset (Fin s → Fin n → Fin b) :=
    Finset.univ.filter fun h ↦
      3 * (k : ℝ) * Vmax ≤ (∑ t : Fin s, truncBlockVarMat Z L (h t)).trace
  have hBadLoad : ((b : ℝ) ^ (s * n))⁻¹ * (BadLoad.card : ℝ) ≤ δ / 8 := by
    have hsub : BadLoad ⊆ Finset.univ.biUnion fun p : Fin s × Fin b ↦
        Finset.univ.filter fun h : Fin s → Fin n → Fin b ↦ L ≤ bucketLoad Z (h p.1) p.2 := by
      intro h hh
      obtain ⟨t, r, htr⟩ := (Finset.mem_filter.mp hh).2
      exact Finset.mem_biUnion.mpr ⟨(t, r), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr.le⟩⟩
    have hcard_le : (BadLoad.card : ℝ) ≤
        ∑ p : Fin s × Fin b,
          ((Finset.univ.filter fun h : Fin s → Fin n → Fin b ↦
            L ≤ bucketLoad Z (h p.1) p.2).card : ℝ) := by
      have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast this
    have hslice : ∀ p : Fin s × Fin b,
        ((b : ℝ) ^ (s * n))⁻¹ *
          ((Finset.univ.filter fun h : Fin s → Fin n → Fin b ↦
            L ≤ bucketLoad Z (h p.1) p.2).card : ℝ) ≤
          Real.exp (-2 * L + 8 * (3 * (k : ℝ) / (b : ℝ))) := by
      intro p
      let F1 := Finset.univ.filter fun h : Fin n → Fin b ↦ L ≤ bucketLoad Z h p.2
      let e : { h : Fin s → Fin n → Fin b // L ≤ bucketLoad Z (h p.1) p.2 } ≃
          { h : Fin n → Fin b // L ≤ bucketLoad Z h p.2 } ×
            ({ t : Fin s // t ≠ p.1 } → Fin n → Fin b) :=
        { toFun := fun h ↦ (⟨h.1 p.1, h.2⟩, fun t ↦ h.1 t.1)
          invFun := fun q ↦ ⟨fun t ↦ if ht : t = p.1 then q.1.1 else q.2 ⟨t, ht⟩, by
            simp [q.1.2]⟩
          left_inv := fun ⟨h, hh⟩ ↦ by
            apply Subtype.ext; funext t
            by_cases ht : t = p.1
            · subst ht; simp
            · simp [ht]
          right_inv := fun ⟨⟨h0, hh0⟩, f⟩ ↦ by
            apply Prod.ext
            · apply Subtype.ext; simp
            · funext ⟨t, ht⟩; simp [ht] }
      have hcard_p := Fintype.card_congr e
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin] at hcard_p
      have hsub_s : Fintype.card { t : Fin s // t ≠ p.1 } + 1 = s := by
        have h1 : Fintype.card { t : Fin s // t = p.1 } = 1 := Fintype.card_unique
        have h2 : Fintype.card { t : Fin s // t ≠ p.1 } =
            Fintype.card (Fin s) - Fintype.card { t : Fin s // t = p.1 } :=
          Fintype.card_subtype_compl (p := fun t : Fin s ↦ t = p.1)
        rw [h1, Fintype.card_fin] at h2
        omega
      have hLHS_card : ((Finset.univ.filter fun h : Fin s → Fin n → Fin b ↦
            L ≤ bucketLoad Z (h p.1) p.2).card : ℝ) =
          (F1.card : ℝ) * ((b : ℝ) ^ n) ^ (Fintype.card { t : Fin s // t ≠ p.1 }) := by
        have h1 : (Finset.univ.filter fun h : Fin s → Fin n → Fin b ↦
            L ≤ bucketLoad Z (h p.1) p.2).card =
            Fintype.card { h : Fin s → Fin n → Fin b // L ≤ bucketLoad Z (h p.1) p.2 } :=
          (Fintype.card_subtype _).symm
        have h2 : F1.card = Fintype.card { h : Fin n → Fin b // L ≤ bucketLoad Z h p.2 } :=
          (Fintype.card_subtype _).symm
        rw [h1, hcard_p, ← h2]
        push_cast; rfl
      rw [hLHS_card]
      have hpow_sn : (b : ℝ) ^ (s * n) =
          (b : ℝ) ^ n * ((b : ℝ) ^ n) ^ (Fintype.card { t : Fin s // t ≠ p.1 }) := by
        rw [← pow_succ', hsub_s, ← pow_mul, mul_comm n s]
      have hcancel : ((b : ℝ) ^ (s * n))⁻¹ *
          ((F1.card : ℝ) * ((b : ℝ) ^ n) ^ (Fintype.card { t : Fin s // t ≠ p.1 })) =
          ((b : ℝ) ^ n)⁻¹ * (F1.card : ℝ) := by
        rw [hpow_sn]
        field_simp [hb_pos.ne']
      rw [hcancel]
      exact osnap_single_bucketLoad_tail hb hZ_op (div_le_div_of_nonneg_right hZ_tr hb_pos.le) p.2
    calc ((b : ℝ) ^ (s * n))⁻¹ * (BadLoad.card : ℝ)
        ≤ ∑ p : Fin s × Fin b, ((b : ℝ) ^ (s * n))⁻¹ *
            ((Finset.univ.filter fun h : Fin s → Fin n → Fin b ↦
              L ≤ bucketLoad Z (h p.1) p.2).card : ℝ) := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hcard_le (by positivity)
      _ ≤ ∑ _p : Fin s × Fin b, Real.exp (-2 * L + 8 * (3 * (k : ℝ) / (b : ℝ))) :=
          Finset.sum_le_sum fun p _ ↦ hslice p
      _ = ((s * b : ℕ) : ℝ) * Real.exp (-2 * L + 8 * (3 * (k : ℝ) / (b : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin]
      _ ≤ δ / 8 := hL_tail
  have hBadOp : ((b : ℝ) ^ (s * n))⁻¹ * (BadOp.card : ℝ) ≤ δ / 8 :=
    osnap_varSum_spectral_tail hk hb hZ_op hZ_tr hL_pos.le hδ0
  have hBadTr : ((b : ℝ) ^ (s * n))⁻¹ * (BadTr.card : ℝ) ≤ δ / 8 :=
    osnap_varSum_trace_tail hk hb hZ_op hZ_tr hL_pos.le hδ0
  let BadHash := BadLoad ∪ BadOp ∪ BadTr
  have hinner_le : ∀ h : Fin s → Fin n → Fin b,
      ((2 : ℝ) ^ (s * n))⁻¹ *
        ((Finset.univ.filter fun σ : Fin s → Fin n → Bool ↦
          let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
          ε / 12 ≤ spectralOpNorm (Zᵀ * (Sᵀ * S - 1) * Z)).card : ℝ) ≤
      (if h ∈ BadHash then 1 else δ / 8) := by
    intro h
    by_cases hh : h ∈ BadHash
    · simp only [hh, ↓reduceIte]
      let F := Finset.univ.filter fun σ : Fin s → Fin n → Bool ↦
        let S := osnapMatrix s b n (fun t i ↦ (h t i, σ t i))
        ε / 12 ≤ spectralOpNorm (Zᵀ * (Sᵀ * S - 1) * Z)
      have hle := Finset.card_le_univ F
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_bool, ← pow_mul, mul_comm n s] at hle
      have hc : (F.card : ℝ) ≤ (2 : ℝ) ^ (s * n) := by exact_mod_cast hle
      calc ((2 : ℝ) ^ (s * n))⁻¹ * (F.card : ℝ)
          ≤ ((2 : ℝ) ^ (s * n))⁻¹ * (2 : ℝ) ^ (s * n) :=
            mul_le_mul_of_nonneg_left hc (by positivity)
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
    · simp only [hh, ↓reduceIte]
      have hnLoad : h ∉ BadLoad := fun hm ↦
        hh (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
      have hnOp : h ∉ BadOp := fun hm ↦ hh (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
      have hnTr : h ∉ BadTr := fun hm ↦ hh (Finset.mem_union_right _ hm)
      have hload : ∀ t r, bucketLoad Z (h t) r ≤ L := by
        intro t r
        by_contra hgt; push Not at hgt
        exact hnLoad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, r, hgt⟩⟩)
      have htrunc_eq : ∑ t : Fin s, truncBlockVarMat Z L (h t) =
          ∑ t : Fin s, blockVarMat Z (h t) :=
        Finset.sum_congr rfl fun t _ ↦
          truncBlockVarMat_of_le Z L (h t) (hload t)
      have hV_op : spectralOpNorm (∑ t : Fin s, blockVarMat Z (h t)) ≤ Vmax := by
        rw [← htrunc_eq]
        by_contra hgt; push Not at hgt
        exact hnOp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩)
      have hV_tr : (∑ t : Fin s, blockVarMat Z (h t)).trace ≤ 3 * (k : ℝ) * Vmax := by
        rw [← htrunc_eq]
        by_contra hgt; push Not at hgt
        exact hnTr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩)
      exact osnap_cond_spectral_tail hk hs hZ_op hε0 hδ0 hL_ge hVmax_nn hs_ge hV_ratio h
        hload hV_op hV_tr
  have hBadHash_card : (BadHash.card : ℝ) ≤ (BadLoad.card : ℝ) + (BadOp.card : ℝ) +
      (BadTr.card : ℝ) := by
    have h1 := (Finset.card_union_le (BadLoad ∪ BadOp) BadTr).trans
      (Nat.add_le_add_right (Finset.card_union_le BadLoad BadOp) _)
    exact_mod_cast h1
  have hsum_ite_le : ∑ h : Fin s → Fin n → Fin b, (if h ∈ BadHash then (1 : ℝ) else δ / 8) ≤
      (BadHash.card : ℝ) + ((b : ℝ) ^ (s * n)) * (δ / 8) := by
    have hpt : ∀ h : Fin s → Fin n → Fin b,
        (if h ∈ BadHash then (1 : ℝ) else δ / 8) ≤ (if h ∈ BadHash then 1 else 0) + δ / 8 := by
      intro h; split_ifs <;> linarith
    calc ∑ h : Fin s → Fin n → Fin b, (if h ∈ BadHash then (1 : ℝ) else δ / 8)
        ≤ ∑ h : Fin s → Fin n → Fin b, ((if h ∈ BadHash then (1 : ℝ) else 0) + δ / 8) :=
          Finset.sum_le_sum fun h _ ↦ hpt h
      _ = (BadHash.card : ℝ) + ((b : ℝ) ^ (s * n)) * (δ / 8) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            nsmul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
            Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            Fintype.card_fin, ← pow_mul, mul_comm n s, Nat.cast_pow]
  calc ((b : ℝ) ^ (s * n))⁻¹ * ∑ h : Fin s → Fin n → Fin b, _
      ≤ ((b : ℝ) ^ (s * n))⁻¹ * ∑ h : Fin s → Fin n → Fin b,
          (if h ∈ BadHash then (1 : ℝ) else δ / 8) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ hinner_le h) (by positivity)
    _ ≤ ((b : ℝ) ^ (s * n))⁻¹ * ((BadHash.card : ℝ) + ((b : ℝ) ^ (s * n)) * (δ / 8)) :=
        mul_le_mul_of_nonneg_left hsum_ite_le (by positivity)
    _ = ((b : ℝ) ^ (s * n))⁻¹ * (BadHash.card : ℝ) + δ / 8 := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hb_pos.ne'), one_mul]
    _ ≤ ((b : ℝ) ^ (s * n))⁻¹ * ((BadLoad.card : ℝ) + (BadOp.card : ℝ) + (BadTr.card : ℝ)) +
          δ / 8 := by gcongr
    _ = ((b : ℝ) ^ (s * n))⁻¹ * (BadLoad.card : ℝ) +
        ((b : ℝ) ^ (s * n))⁻¹ * (BadOp.card : ℝ) +
        ((b : ℝ) ^ (s * n))⁻¹ * (BadTr.card : ℝ) + δ / 8 := by ring
    _ ≤ δ / 8 + δ / 8 + δ / 8 + δ / 8 := by linarith
    _ = δ / 2 := by ring

end

end Papers.arxiv_2408_08494
