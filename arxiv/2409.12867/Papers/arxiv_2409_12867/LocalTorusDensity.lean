module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahagn Aslanyan, "Complex solutions of
   polynomial equations on the unit circle", arXiv:2409.12867, https://arxiv.org/abs/2409.12867v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12867.Defs

import Papers.arxiv_2409_12867.DimensionDichotomy
import Papers.arxiv_2409_12867.SharpnessAndExamples
import Papers.arxiv_2409_12867.ZariskiDensity
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Local Torus-Density Characterizations (`arXiv:2409.12867v1`, Proposition 3.5 Geometry)

This module formalizes the geometric local torus-density equivalences and reducible-variety
counterexample from Section 3.3 (`tori.tex:543-556`, Proposition 3.5) of Vahagn Aslanyan,
*Complex solutions of polynomial equations on the unit circle* (`arXiv:2409.12867v1`, CC BY 4.0)
under standard Lean axioms:

1. **Formula `(3.1)` equivalences (`proposition_3_5_castLE`, `proposition_3_5_castLE_sumSq`,
   `proposition_3_5_coordFree`)**: for an irreducible complex algebraic variety `V ⊆ ℂ^n` of
   dimension `d`, `V ∩ 𝕊₁^n` is Zariski dense in `V` iff local torus lifting holds near some
   `x₀ ∈ V ∩ 𝕊₁^n`.
2. **Reducible counterexample and irredundant-component theorem
   (`prop_3_5_reducible_unrepaired_counterexample`, `proposition_3_5_reducible_components`)**:
   single-point formula `(3.1)` holds at `(1, 1)` on `{z₀ = z₁} ∪ {z₁ = 2}` despite `V ∩ 𝕊₁²`
   failing to be Zariski dense in `V`; Zariski density holds iff formula `(3.1)` holds on every
   irredundant irreducible component of `V`.
-/

public section

namespace Papers.arxiv_2409_12867

open AlgebraicGeometry Filter Metric Set Topology

section GeometricCriterion

/-- Formula `(3.1)` of `tori.tex:549` for projection onto the first `d` coordinates: there exist
`x₀ ∈ V ∩ 𝕊₁^n` and `ε > 0` such that every `z ∈ 𝕊₁^d` with `‖z - pr(x₀)‖ < ε` lifts to some
`w ∈ 𝕊₁^{n-d}` with `(z, w) ∈ V`. -/
def localTorusDensityCond {n d : ℕ} (hd : d ≤ n) (V : Set (Fin n → ℂ)) : Prop :=
  ∃ x₀ ∈ V ∩ unitTorus n, ∃ ε : ℝ, 0 < ε ∧
    ∀ z ∈ unitTorus d, ‖z - coordProj (Fin.castLE hd) x₀‖ < ε →
      ∃ w ∈ unitTorus (n - d),
        (fun j : Fin n ↦ (Fin.append z w) (j.cast (Nat.add_sub_of_le hd).symm)) ∈ V

/-- Definitional unfolding of `localTorusDensityCond`. -/
theorem localTorusDensityCond_def {n d : ℕ} (hd : d ≤ n) (V : Set (Fin n → ℂ)) :
    localTorusDensityCond hd V ↔
      ∃ x₀ ∈ V ∩ unitTorus n, ∃ ε : ℝ, 0 < ε ∧
        ∀ z ∈ unitTorus d, ‖z - coordProj (Fin.castLE hd) x₀‖ < ε →
          ∃ w ∈ unitTorus (n - d),
            (fun j : Fin n ↦ (Fin.append z w) (j.cast (Nat.add_sub_of_le hd).symm)) ∈ V :=
  Iff.rfl

/-- Polynomial Euclidean sum-of-squares form of formula `(3.1)` along an arbitrary coordinate map
`κ : Fin d → Fin n`: there exist `x₀ ∈ V ∩ 𝕊₁^n` and `ε > 0` such that every `z ∈ 𝕊₁^d` with
`∑ i, |z_i - x_{0, κ(i)}|^2 < ε` lifts to `y ∈ V ∩ 𝕊₁^n` with `coordProj κ y = z`. -/
def localTorusDensitySumSqCond {n d : ℕ} (κ : Fin d → Fin n) (V : Set (Fin n → ℂ)) : Prop :=
  ∃ x₀ ∈ V ∩ unitTorus n, ∃ ε : ℝ, 0 < ε ∧
    ∀ z ∈ unitTorus d, (∑ i : Fin d, Complex.normSq (z i - x₀ (κ i))) < ε →
      ∃ y ∈ V ∩ unitTorus n, coordProj κ y = z

/-- Definitional unfolding of `localTorusDensitySumSqCond`. -/
theorem localTorusDensitySumSqCond_def {n d : ℕ} (κ : Fin d → Fin n) (V : Set (Fin n → ℂ)) :
    localTorusDensitySumSqCond κ V ↔
      ∃ x₀ ∈ V ∩ unitTorus n, ∃ ε : ℝ, 0 < ε ∧
        ∀ z ∈ unitTorus d, (∑ i : Fin d, Complex.normSq (z i - x₀ (κ i))) < ε →
          ∃ y ∈ V ∩ unitTorus n, coordProj κ y = z :=
  Iff.rfl

private lemma append_mem_unitTorus_iff {n d : ℕ} (hd : d ≤ n) (z : Fin d → ℂ)
    (w : Fin (n - d) → ℂ) :
    (fun j : Fin n ↦ (Fin.append z w) (j.cast (Nat.add_sub_of_le hd).symm)) ∈ unitTorus n ↔
      z ∈ unitTorus d ∧ w ∈ unitTorus (n - d) := by
  simp only [mem_unitTorus_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun l ↦ ?_⟩
    · have hi := h (Fin.castLE hd i)
      have hc : (Fin.castLE hd i).cast (Nat.add_sub_of_le hd).symm = Fin.castAdd (n - d) i := by
        ext; rfl
      rwa [hc, Fin.append_left] at hi
    · have hl := h ⟨d + l.1, by omega⟩
      have hc : (⟨d + l.1, by omega⟩ : Fin n).cast (Nat.add_sub_of_le hd).symm =
          Fin.natAdd d l := by
        ext; rfl
      rwa [hc, Fin.append_right] at hl
  · rintro ⟨hz, hw⟩ j
    by_cases hjd : j.1 < d
    · have hc : j.cast (Nat.add_sub_of_le hd).symm = Fin.castAdd (n - d) ⟨j.1, hjd⟩ := by ext; rfl
      rw [hc, Fin.append_left]; exact hz _
    · have hc : j.cast (Nat.add_sub_of_le hd).symm = Fin.natAdd d ⟨j.1 - d, by omega⟩ := by
        ext; dsimp; omega
      rw [hc, Fin.append_right]; exact hw _

private lemma coordProj_append {n d : ℕ} (hd : d ≤ n) (z : Fin d → ℂ) (w : Fin (n - d) → ℂ) :
    coordProj (Fin.castLE hd)
      (fun j : Fin n ↦ (Fin.append z w) (j.cast (Nat.add_sub_of_le hd).symm)) = z := by
  ext i
  rw [coordProj_apply]
  have hc : (Fin.castLE hd i).cast (Nat.add_sub_of_le hd).symm = Fin.castAdd (n - d) i := by
    ext; rfl
  rw [hc, Fin.append_left]

private lemma exists_append_iff_exists_coordProj {n d : ℕ} (hd : d ≤ n) {V : Set (Fin n → ℂ)}
    {z : Fin d → ℂ} (hz : z ∈ unitTorus d) :
    (∃ w ∈ unitTorus (n - d),
      (fun j : Fin n ↦ (Fin.append z w) (j.cast (Nat.add_sub_of_le hd).symm)) ∈ V) ↔
      ∃ y ∈ V ∩ unitTorus n, coordProj (Fin.castLE hd) y = z := by
  constructor
  · rintro ⟨w, hwT, hwV⟩
    refine ⟨fun j ↦ (Fin.append z w) (j.cast (Nat.add_sub_of_le hd).symm),
      ⟨hwV, (append_mem_unitTorus_iff hd z w).2 ⟨hz, hwT⟩⟩, coordProj_append hd z w⟩
  · rintro ⟨y, ⟨hyV, hyT⟩, hyz⟩
    let w : Fin (n - d) → ℂ := fun l ↦ y ⟨d + l.1, by omega⟩
    have hwT : w ∈ unitTorus (n - d) :=
      mem_unitTorus_iff.2 fun l ↦ (mem_unitTorus_iff.1 hyT) ⟨d + l.1, by omega⟩
    have hyeq : (fun j : Fin n ↦ (Fin.append z w) (j.cast (Nat.add_sub_of_le hd).symm)) = y := by
      ext j
      by_cases hjd : j.1 < d
      · have hj_eq : j.cast (Nat.add_sub_of_le hd).symm = Fin.castAdd (n - d) ⟨j.1, hjd⟩ := by
          ext; rfl
        rw [hj_eq, Fin.append_left, ← hyz, coordProj_apply]
        rfl
      · have hsub : j.1 - d < n - d := by omega
        have hj_eq : j.cast (Nat.add_sub_of_le hd).symm = Fin.natAdd d ⟨j.1 - d, hsub⟩ := by
          ext; dsimp; omega
        rw [hj_eq, Fin.append_right]
        dsimp [w]
        congr 1
        ext; dsimp; omega
    exact ⟨w, hwT, hyeq.symm ▸ hyV⟩

/-- Equivalence of the `Pi`-norm formulation `localTorusDensityCond` and the Euclidean
sum-of-squares formulation `localTorusDensitySumSqCond (Fin.castLE hd)`. -/
theorem localTorusDensityCond_iff_sumSq {n d : ℕ} (hd : d ≤ n) (V : Set (Fin n → ℂ)) :
    localTorusDensityCond hd V ↔ localTorusDensitySumSqCond (Fin.castLE hd) V := by
  rw [localTorusDensityCond_def, localTorusDensitySumSqCond_def]
  constructor
  · rintro ⟨x₀, hx₀, ε, hε, hlift⟩
    refine ⟨x₀, hx₀, ε ^ 2, sq_pos_of_pos hε, fun z hz hsum ↦ ?_⟩
    rw [← exists_append_iff_exists_coordProj hd hz]
    refine hlift z hz ((pi_norm_lt_iff hε).2 fun i ↦ ?_)
    have hi_le : Complex.normSq (z i - x₀ (Fin.castLE hd i)) ≤
        ∑ j : Fin d, Complex.normSq (z j - x₀ (Fin.castLE hd j)) :=
      Finset.single_le_sum (f := fun j : Fin d ↦ Complex.normSq (z j - x₀ (Fin.castLE hd j)))
        (fun j _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i)
    have hsq_lt : ‖z i - x₀ (Fin.castLE hd i)‖ ^ 2 < ε ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      exact lt_of_le_of_lt hi_le hsum
    have hn0 : 0 ≤ ‖z i - x₀ (Fin.castLE hd i)‖ := norm_nonneg _
    rw [Pi.sub_apply, coordProj_apply]
    nlinarith
  · rintro ⟨x₀, hx₀, δ, hδ, hlift⟩
    let ε : ℝ := Real.sqrt (δ / ((d : ℝ) + 1))
    have hε : 0 < ε := Real.sqrt_pos.2 (div_pos hδ (by positivity))
    refine ⟨x₀, hx₀, ε, hε, fun z hz hnorm ↦ ?_⟩
    rw [exists_append_iff_exists_coordProj hd hz]
    refine hlift z hz ?_
    have hle_each : ∀ i : Fin d, Complex.normSq (z i - x₀ (Fin.castLE hd i)) ≤ ε ^ 2 := fun i ↦ by
      have hi : ‖z i - x₀ (Fin.castLE hd i)‖ ≤ ‖z - coordProj (Fin.castLE hd) x₀‖ := by
        simpa [Pi.sub_apply, coordProj_apply] using
          norm_le_pi_norm (z - coordProj (Fin.castLE hd) x₀) i
      have hlt : ‖z i - x₀ (Fin.castLE hd i)‖ ≤ ε := hi.trans hnorm.le
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hlt 2
    have hsum_le : (∑ i : Fin d, Complex.normSq (z i - x₀ (Fin.castLE hd i))) ≤
        (d : ℝ) * (δ / ((d : ℝ) + 1)) := by
      calc (∑ i : Fin d, Complex.normSq (z i - x₀ (Fin.castLE hd i)))
          ≤ ∑ _ : Fin d, ε ^ 2 := Finset.sum_le_sum fun i _ ↦ hle_each i
        _ = (d : ℝ) * (ε ^ 2) := by simp
        _ = (d : ℝ) * (δ / ((d : ℝ) + 1)) := by
            rw [Real.sq_sqrt (div_nonneg hδ.le (by positivity))]
    have hstrict : (d : ℝ) * (δ / ((d : ℝ) + 1)) < ((d : ℝ) + 1) * (δ / ((d : ℝ) + 1)) :=
      mul_lt_mul_of_pos_right (lt_add_one (d : ℝ)) (div_pos hδ (by positivity))
    have hcancel : ((d : ℝ) + 1) * (δ / ((d : ℝ) + 1)) = δ :=
      mul_div_cancel₀ δ (by positivity)
    linarith

private lemma infinite_unitCircle_arc {u : ℂ} (hu : u ∈ unitCircle) {r : ℝ} (hr : 0 < r) :
    {ζ ∈ unitCircle | ‖ζ - u‖ < r}.Infinite := by
  let δ : ℝ := min (Real.pi / 2) (min 1 (r / 4))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min one_pos (by positivity))
  let γ : ℝ → ℂ := fun θ ↦ u * Complex.exp ((θ : ℂ) * Complex.I)
  have hu_ne : u ≠ 0 := ne_zero_of_mem_unitCircle hu
  have hγ_inj : Set.InjOn γ (Set.Ioo 0 δ) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hexp := mul_left_cancel₀ hu_ne heq
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    have hk_im : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
      have hdiff : ((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; linear_combination hk
      have hdiff_real : θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi) :=
        Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hdiff)
      linarith
    have hlt : |θ₁ - θ₂| < Real.pi / 2 := by
      rw [abs_lt]
      have hδ1 : δ ≤ Real.pi / 2 := min_le_left _ _
      constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
    have hk0 : k = 0 := by
      by_contra hk_ne
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
      have hbig : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        nlinarith [Real.pi_pos]
      have hd_eq : θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi) := by linarith
      rw [hd_eq] at hlt
      linarith [Real.pi_pos]
    subst hk0
    simpa using hk_im
  have hγ_mem : Set.MapsTo γ (Set.Ioo 0 δ) {ζ ∈ unitCircle | ‖ζ - u‖ < r} := by
    intro θ hθ
    have hre_exp : (((θ : ℂ) * Complex.I)).re = 0 := by simp
    have hexp_uc : Complex.exp ((θ : ℂ) * Complex.I) ∈ unitCircle :=
      mem_unitCircle_iff.2 (by rw [Complex.norm_exp, hre_exp, Real.exp_zero])
    refine ⟨mul_mem_unitCircle hu hexp_uc, ?_⟩
    have hnorm_u : ‖u‖ = 1 := mem_unitCircle_iff.1 hu
    have hθ_norm : ‖(θ : ℂ) * Complex.I‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hθ.1]
      exact hθ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc ‖u * Complex.exp ((θ : ℂ) * Complex.I) - u‖
        = ‖u * (Complex.exp ((θ : ℂ) * Complex.I) - 1)‖ := by ring_nf
      _ = ‖u‖ * ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := norm_mul _ _
      _ = ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := by rw [hnorm_u, one_mul]
      _ ≤ 2 * ‖(θ : ℂ) * Complex.I‖ := Complex.norm_exp_sub_one_le hθ_norm
      _ = 2 * θ := by
          rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
            abs_of_pos hθ.1]
      _ < r := by
          have hδr : δ ≤ r / 4 := (min_le_right _ _).trans (min_le_right _ _)
          linarith [hθ.2]
  exact ((Set.Ioo_infinite hδ_pos).image hγ_inj).mono hγ_mem.image_subset

/-- Sufficiency of local torus lifting along any injective `d`-coordinate map `κ : Fin d ↪ Fin n`:
if `V ⊆ ℂ^n` is an irreducible variety of complex dimension `d` satisfying
`localTorusDensitySumSqCond κ V`, then `V ∩ 𝕊₁^n` is Zariski dense in `V`. -/
theorem zariskiDense_of_localTorusDensitySumSq {n d : ℕ} {V : Set (Fin n → ℂ)}
    (κ : Fin d ↪ Fin n) (hV_closed : IsAlgebraicVariety V) (hV_irr : IsIrreducibleVariety V)
    (hV_dim : complexDim V = (d : WithBot ℕ∞))
    (hloc : localTorusDensitySumSqCond κ V) :
    ZariskiDenseIn (V ∩ unitTorus n) V := by
  obtain ⟨x₀, ⟨hx₀V, hx₀T⟩, ε, hε, hlift⟩ := hloc
  have hdn : d ≤ n := by
    have hc := Fintype.card_le_of_injective κ κ.injective
    simpa using hc
  let r : ℝ := Real.sqrt (ε / ((d : ℝ) + 1))
  have hr_pos : 0 < r := Real.sqrt_pos.2 (div_pos hε (by positivity))
  let S_arc : Fin d → Set ℂ := fun i ↦ {ζ ∈ unitCircle | ‖ζ - x₀ (κ i)‖ < r}
  have hS_inf : ∀ i : Fin d, (S_arc i).Infinite :=
    fun i ↦ infinite_unitCircle_arc ((mem_unitTorus_iff.1 hx₀T) (κ i)) hr_pos
  let Z : Set (Fin n → ℂ) := MvPolynomial.zariskiClosure ℂ (V ∩ unitTorus n)
  have hZ_cl : IsAlgebraicVariety Z := by
    rw [isAlgebraicVariety_def]
    dsimp only [Z]
    rw [MvPolynomial.zariskiClosure_apply]
    exact isClosed_affineZariski_zeroLocus _
  have hZ_sub_V : Z ⊆ V := by
    have hV_zc : MvPolynomial.zariskiClosure ℂ V = V :=
      isClosed_affineZariski_iff_zariskiClosure.1 (isAlgebraicVariety_def V ▸ hV_closed)
    exact hV_zc ▸ (MvPolynomial.zariskiClosure ℂ).monotone Set.inter_subset_left
  have hx₀Z : x₀ ∈ Z := (MvPolynomial.zariskiClosure ℂ).le_closure _ ⟨hx₀V, hx₀T⟩
  have hpi_sub : Set.pi Set.univ S_arc ⊆ coordProj κ '' Z := by
    intro z hz_pi
    have hzT : z ∈ unitTorus d := mem_unitTorus_iff.2 fun i ↦ (hz_pi i (Set.mem_univ i)).1
    have hsum_lt : (∑ i : Fin d, Complex.normSq (z i - x₀ (κ i))) < ε := by
      have hle_each : ∀ i : Fin d, Complex.normSq (z i - x₀ (κ i)) ≤ r ^ 2 := fun i ↦ by
        rw [Complex.normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hz_pi i (Set.mem_univ i)).2.le 2
      have hsum_le : (∑ i : Fin d, Complex.normSq (z i - x₀ (κ i))) ≤
          (d : ℝ) * (ε / ((d : ℝ) + 1)) := by
        calc (∑ i : Fin d, Complex.normSq (z i - x₀ (κ i)))
            ≤ ∑ _ : Fin d, r ^ 2 := Finset.sum_le_sum fun i _ ↦ hle_each i
          _ = (d : ℝ) * (r ^ 2) := by simp
          _ = (d : ℝ) * (ε / ((d : ℝ) + 1)) := by
              rw [Real.sq_sqrt (div_nonneg hε.le (by positivity))]
      have hstrict : (d : ℝ) * (ε / ((d : ℝ) + 1)) < ((d : ℝ) + 1) * (ε / ((d : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one (d : ℝ)) (div_pos hε (by positivity))
      have hcancel : ((d : ℝ) + 1) * (ε / ((d : ℝ) + 1)) = ε :=
        mul_div_cancel₀ ε (by positivity)
      linarith
    obtain ⟨y, hyVT, hyz⟩ := hlift z hzT hsum_lt
    exact ⟨y, (MvPolynomial.zariskiClosure ℂ).le_closure _ hyVT, hyz⟩
  have hdom_Z : IsDominantProj Z κ := by
    rw [isDominantProj_def]
    refine Set.eq_univ_of_univ_subset ?_
    have hpi_zar : MvPolynomial.zariskiClosure ℂ (Set.pi Set.univ S_arc) = Set.univ := by
      rw [MvPolynomial.zariskiClosure_apply, MvPolynomial.vanishingIdeal_pi_eq_bot hS_inf,
        MvPolynomial.zeroLocus_bot, Set.top_eq_univ]
    rw [← hpi_zar]
    exact (MvPolynomial.zariskiClosure ℂ).monotone hpi_sub
  have hd_le_Z : (d : WithBot ℕ∞) ≤ complexDim Z := by
    rw [complexDim_eq_iSup_dominantProj hZ_cl]
    exact le_iSup₂_of_le d hdn (le_iSup_of_le ⟨κ, hdom_Z⟩ le_rfl)
  rw [zariskiDenseIn_def]
  refine ⟨Set.inter_subset_left, ?_⟩
  by_contra hnot_sub
  have hZ_ne_V : Z ≠ V := fun heq ↦ hnot_sub heq.symm.subset
  let I_V := MvPolynomial.vanishingIdeal ℂ V
  let I_Z := MvPolynomial.vanishingIdeal ℂ Z
  have hI_prime : I_V.IsPrime :=
    isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1
      (isIrreducibleVariety_def V ▸ hV_irr)
  have hlt_ideal : I_V < I_Z := by
    refine lt_of_le_of_ne (MvPolynomial.vanishingIdeal_anti_mono hZ_sub_V) fun heq ↦ hZ_ne_V ?_
    have hcZ : MvPolynomial.zariskiClosure ℂ Z = Z :=
      isClosed_affineZariski_iff_zariskiClosure.1 (isAlgebraicVariety_def Z ▸ hZ_cl)
    have hcV : MvPolynomial.zariskiClosure ℂ V = V :=
      isClosed_affineZariski_iff_zariskiClosure.1 (isAlgebraicVariety_def V ▸ hV_closed)
    dsimp only [I_V, I_Z] at heq
    rw [← hcZ, ← hcV, MvPolynomial.zariskiClosure_apply, MvPolynomial.zariskiClosure_apply, heq]
  have hIZ_ne_top : I_Z ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ I_Z := htop ▸ Submodule.mem_top
    simpa using h1 x₀ hx₀Z
  have hring_le := TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt_ideal
  have hring_V : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I_V) = (d : WithBot ℕ∞) := by
    rw [← topologicalKrullDim_subspace_eq_ringKrullDim_quotient
      (isAlgebraicVariety_def V ▸ hV_closed), ← complexDim_def, hV_dim]
  have hring_Z : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I_Z) = complexDim Z := by
    rw [← topologicalKrullDim_subspace_eq_ringKrullDim_quotient
      (isAlgebraicVariety_def Z ▸ hZ_cl), ← complexDim_def]
  rw [hring_V, hring_Z] at hring_le
  have hZ_le_n : complexDim Z ≤ (n : WithBot ℕ∞) := by
    let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
    have hmono : @topologicalKrullDim {x // x ∈ Z} _ ≤
        @topologicalKrullDim {x // x ∈ (Set.univ : Set (Fin n → ℂ))} _ :=
      topologicalKrullDim_subspace_mono (Set.subset_univ Z)
    have huniv : @topologicalKrullDim {x // x ∈ (Set.univ : Set (Fin n → ℂ))} _ =
        (n : WithBot ℕ∞) := by
      rw [(Homeomorph.Set.univ (Fin n → ℂ)).isHomeomorph.topologicalKrullDim_eq,
        topologicalKrullDim_affineZariski_eq]
      simp
    exact (complexDim_def Z ▸ hmono).trans_eq huniv
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 (fun hb : complexDim Z = ⊥ ↦ by
    rw [hb] at hd_le_Z
    exact not_le_of_gt (WithBot.bot_lt_coe (d : ℕ∞)) hd_le_Z)
  rw [← ha] at hd_le_Z hZ_le_n hring_le
  have hatop : a ≠ ⊤ := fun ht ↦ by
    rw [ht] at hZ_le_n
    exact not_lt_of_ge hZ_le_n (WithBot.coe_lt_coe.2 (ENat.natCast_lt_top n))
  obtain ⟨m, rfl⟩ := WithTop.ne_top_iff_exists.1 hatop
  have hdm : d ≤ m := ENat.natCast_le_natCast.1 (WithBot.coe_le_coe.1 hd_le_Z)
  have hring_le' : ((m + 1 : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by push_cast; exact hring_le
  have hm1 : m + 1 ≤ d := ENat.natCast_le_natCast.1 (WithBot.coe_le_coe.1 hring_le')
  omega

/-- Proposition 3.5 (`tori.tex:545-556`, formula `(3.1)`): for an irreducible complex algebraic
variety `V ⊆ ℂ^n` of dimension `d` whose projection onto the first `d` coordinates is dominant,
`V ∩ 𝕊₁^n` is Zariski dense in `V` iff formula `(3.1)` holds (`localTorusDensityCond`). -/
theorem proposition_3_5_castLE {n d : ℕ} (hd : d ≤ n) {V : Set (Fin n → ℂ)}
    (hV_closed : IsAlgebraicVariety V) (hV_irr : IsIrreducibleVariety V)
    (hV_dim : complexDim V = (d : WithBot ℕ∞))
    (hdom : IsDominantProj V (Fin.castLE hd)) :
    ZariskiDenseIn (V ∩ unitTorus n) V ↔ localTorusDensityCond hd V := by
  constructor
  · intro hzd
    obtain ⟨U, F, hU_open, _, ⟨z₀, hz₀U, hz₀T⟩, _, hF_graph, hF_eq⟩ :=
      (theorem_1_3_star hd hV_closed hV_irr hV_dim hdom).1 hzd
    have hF_ut : ∀ z ∈ U, z ∈ unitTorus d → F z ∈ unitTorus (n - d) := fun z hzU hzT ↦ by
      rw [mem_unitTorus_iff]
      intro l
      rw [mem_unitCircle_iff_mul_star_eq_one]
      have hz_star : z ∈ U ∩ starSet U := by
        refine ⟨hzU, ?_⟩
        rw [mem_starSet_iff, starTuple_eq_self_of_mem_unitTorus hzT]
        exact ⟨unitTorus_subset_nonzeroTorus d hzT, hzU⟩
      have hl := hF_eq z hz_star l
      rw [starTuple_eq_self_of_mem_unitTorus hzT] at hl
      simpa [mul_comm] using hl
    let x₀ : Fin n → ℂ :=
      fun j ↦ (Fin.append z₀ (F z₀)) (j.cast (Nat.add_sub_of_le hd).symm)
    have hx₀_mem : x₀ ∈ V ∩ unitTorus n :=
      ⟨hF_graph z₀ hz₀U, (append_mem_unitTorus_iff hd z₀ (F z₀)).2 ⟨hz₀T, hF_ut z₀ hz₀U hz₀T⟩⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU_open z₀ hz₀U
    refine ⟨x₀, hx₀_mem, ε, hε, fun z hzT hnorm ↦ ?_⟩
    have hproj : coordProj (Fin.castLE hd) x₀ = z₀ := coordProj_append hd z₀ (F z₀)
    have hzU : z ∈ U := hball (by rwa [Metric.mem_ball, dist_eq_norm, ← hproj])
    exact ⟨F z, hF_ut z hzU hzT, hF_graph z hzU⟩
  · intro hloc
    exact zariskiDense_of_localTorusDensitySumSq ⟨Fin.castLE hd, Fin.castLE_injective hd⟩
      hV_closed hV_irr hV_dim ((localTorusDensityCond_iff_sumSq hd V).1 hloc)

/-- Polynomial Euclidean sum-of-squares form of Proposition 3.5 (`tori.tex:549`). -/
theorem proposition_3_5_castLE_sumSq {n d : ℕ} (hd : d ≤ n) {V : Set (Fin n → ℂ)}
    (hV_closed : IsAlgebraicVariety V) (hV_irr : IsIrreducibleVariety V)
    (hV_dim : complexDim V = (d : WithBot ℕ∞))
    (hdom : IsDominantProj V (Fin.castLE hd)) :
    ZariskiDenseIn (V ∩ unitTorus n) V ↔ localTorusDensitySumSqCond (Fin.castLE hd) V :=
  (proposition_3_5_castLE hd hV_closed hV_irr hV_dim hdom).trans
    (localTorusDensityCond_iff_sumSq hd V)

private lemma zariskiHomeomorph_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
    IsHomeomorph (fun x : Fin n → ℂ ↦ fun i ↦ x (σ i)) := by
  let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
  let pMap : Equiv.Perm (Fin n) → (Fin n → ℂ) → (Fin n → ℂ) := fun τ x i ↦ x (τ i)
  have hcont : ∀ τ : Equiv.Perm (Fin n), Continuous (pMap τ) := fun τ ↦ by
    rw [continuous_iff_isClosed]
    intro S hS
    obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.1 hS
    refine isClosed_affineZariski_iff.2
      ⟨Ideal.span ((MvPolynomial.rename τ) '' (I : Set (MvPolynomial (Fin n) ℂ))), ?_⟩
    ext x
    rw [Set.mem_preimage, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.mem_zeroLocus_iff,
      Ideal.span]
    constructor
    · intro hx q hq
      have h := hx (MvPolynomial.rename τ q) (Submodule.subset_span ⟨q, hq, rfl⟩)
      change MvPolynomial.eval (fun i ↦ x (τ i)) q = 0
      simpa [MvPolynomial.aeval_def, MvPolynomial.eval_rename, Function.comp_def] using h
    · intro hx p hp
      refine Submodule.span_induction (p := fun p _ ↦ MvPolynomial.aeval x p = 0) ?_
        (map_zero _) (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun a b _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
      rintro _ ⟨q, hq, rfl⟩
      have h := hx q hq
      change MvPolynomial.eval x (MvPolynomial.rename τ q) = 0
      rw [MvPolynomial.eval_rename, Function.comp_def]
      rw [MvPolynomial.aeval_def] at h
      exact h
  let h : (Fin n → ℂ) ≃ₜ (Fin n → ℂ) :=
    { toFun := pMap σ
      invFun := pMap σ.symm
      left_inv := fun x ↦ by ext i; simp [pMap]
      right_inv := fun x ↦ by ext i; simp [pMap]
      continuous_toFun := hcont σ
      continuous_invFun := hcont σ.symm }
  exact h.isHomeomorph

/-- Coordinate-free Proposition 3.5 (removing the WLOG coordinate-ordering assumption): for any
irreducible algebraic variety `V ⊆ ℂ^n` of complex dimension `d`, `V ∩ 𝕊₁^n` is Zariski dense in
`V` iff `localTorusDensitySumSqCond κ V` holds for some injective `κ : Fin d ↪ Fin n` (and in fact
for every dominant `κ : Fin d ↪ Fin n`). -/
theorem proposition_3_5_coordFree {n d : ℕ} {V : Set (Fin n → ℂ)}
    (hV_closed : IsAlgebraicVariety V) (hV_irr : IsIrreducibleVariety V)
    (hV_dim : complexDim V = (d : WithBot ℕ∞)) :
    ZariskiDenseIn (V ∩ unitTorus n) V ↔
      ∃ κ : Fin d ↪ Fin n, localTorusDensitySumSqCond κ V := by
  constructor
  · intro hzd
    obtain ⟨κ, hdom⟩ := exists_dominantProj_of_complexDim hV_closed hV_irr hV_dim
    have hd : d ≤ n := by
      have hc := Fintype.card_le_of_injective κ κ.injective
      simpa using hc
    classical
    let e₁ : Fin d ≃ {j : Fin n // j.1 < d} :=
      { toFun := fun i ↦ ⟨Fin.castLE hd i, i.2⟩
        invFun := fun j ↦ ⟨j.1.1, j.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    let e₂ : Fin d ≃ {j : Fin n // j ∈ Set.range κ} := Equiv.ofInjective κ κ.injective
    let σ : Equiv.Perm (Fin n) := Equiv.extendSubtype (e₁.symm.trans e₂)
    have hσ_cast : ∀ i : Fin d, σ (Fin.castLE hd i) = κ i := fun i ↦ by
      have hm : (Fin.castLE hd i).1 < d := i.2
      dsimp [σ]
      rw [Equiv.extendSubtype_apply_of_mem _ (Fin.castLE hd i) hm]
      rfl
    let pMap : (Fin n → ℂ) → (Fin n → ℂ) := fun x j ↦ x (σ j)
    let pInv : (Fin n → ℂ) → (Fin n → ℂ) := fun y j ↦ y (σ.symm j)
    have hp_left : ∀ x, pInv (pMap x) = x := fun x ↦ by ext j; simp [pMap, pInv]
    have hp_right : ∀ y, pMap (pInv y) = y := fun y ↦ by ext j; simp [pMap, pInv]
    let V' : Set (Fin n → ℂ) := pMap '' V
    have hhomeo := zariskiHomeomorph_perm σ
    have hcl_img : ∀ S : Set (Fin n → ℂ),
        MvPolynomial.zariskiClosure ℂ (pMap '' S) = pMap '' MvPolynomial.zariskiClosure ℂ S := by
      let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
      intro S
      rw [← closure_affineZariski_eq_zariskiClosure, ← closure_affineZariski_eq_zariskiClosure]
      exact (hhomeo.homeomorph.image_closure S).symm
    have hV'_cl : IsAlgebraicVariety V' := by
      let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
      rw [isAlgebraicVariety_def]
      exact hhomeo.isClosedMap V (isAlgebraicVariety_def V ▸ hV_closed)
    have hV'_irr : IsIrreducibleVariety V' := by
      let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
      rw [isIrreducibleVariety_def]
      exact (isIrreducibleVariety_def V ▸ hV_irr).image pMap hhomeo.continuous.continuousOn
    have hV'_dim : complexDim V' = (d : WithBot ℕ∞) := by
      let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
      let eSub : {x // x ∈ V} ≃ₜ {y // y ∈ V'} :=
        { toFun := fun x ↦ ⟨pMap x.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦ ⟨pInv y.1, by
            obtain ⟨x, hx, hyx⟩ := y.2; rw [← hyx, hp_left]; exact hx⟩
          left_inv := fun x ↦ Subtype.ext (hp_left x.1)
          right_inv := fun y ↦ Subtype.ext (hp_right y.1)
          continuous_toFun := (hhomeo.continuous.comp continuous_subtype_val).subtype_mk
            fun x ↦ ⟨x.1, x.2, rfl⟩
          continuous_invFun :=
            ((zariskiHomeomorph_perm σ.symm).continuous.comp continuous_subtype_val).subtype_mk
              fun y ↦ by
                dsimp only [Function.comp_apply]
                obtain ⟨x, hx, hyx⟩ := y.2
                rw [← hyx]
                change pInv (pMap x) ∈ V
                rw [hp_left]
                exact hx }
      rw [complexDim_def, ← eSub.isHomeomorph.topologicalKrullDim_eq, ← complexDim_def, hV_dim]
    have hdom' : IsDominantProj V' (Fin.castLE hd) := by
      rw [isDominantProj_def]
      have himg : coordProj (Fin.castLE hd) '' V' = coordProj κ '' V := by
        ext z; simp only [V', Set.mem_image]
        constructor
        · rintro ⟨_, ⟨x, hxV, rfl⟩, rfl⟩
          exact ⟨x, hxV, funext fun i ↦ by simp [coordProj_apply, pMap, hσ_cast]⟩
        · rintro ⟨x, hxV, rfl⟩
          exact ⟨pMap x, ⟨x, hxV, rfl⟩, funext fun i ↦ by simp [coordProj_apply, pMap, hσ_cast]⟩
      rw [himg]
      exact isDominantProj_def V κ ▸ hdom
    have hut_img : V' ∩ unitTorus n = pMap '' (V ∩ unitTorus n) := by
      ext y; simp only [V', Set.mem_inter_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨x, hxV, rfl⟩, hyT⟩
        refine ⟨x, ⟨hxV, mem_unitTorus_iff.2 fun j ↦ ?_⟩, rfl⟩
        simpa [pMap] using (mem_unitTorus_iff.1 hyT) (σ.symm j)
      · rintro ⟨x, ⟨hxV, hxT⟩, rfl⟩
        exact ⟨⟨x, hxV, rfl⟩, mem_unitTorus_iff.2 fun j ↦ (mem_unitTorus_iff.1 hxT) (σ j)⟩
    have hzd' : ZariskiDenseIn (V' ∩ unitTorus n) V' := by
      rw [zariskiDenseIn_def, hut_img, hcl_img]
      exact ⟨Set.image_mono Set.inter_subset_left,
        Set.image_mono (zariskiDenseIn_def (V ∩ unitTorus n) V ▸ hzd).2⟩
    obtain ⟨y₀, hy₀, ε, hε, hlift⟩ :=
      (proposition_3_5_castLE_sumSq hd hV'_cl hV'_irr hV'_dim hdom').1 hzd'
    rw [hut_img] at hy₀
    obtain ⟨x₀, hx₀, rfl⟩ := hy₀
    refine ⟨κ, x₀, hx₀, ε, hε, fun z hz hsum ↦ ?_⟩
    have hsum' : (∑ i : Fin d, Complex.normSq (z i - pMap x₀ (Fin.castLE hd i))) < ε := by
      simpa [pMap, hσ_cast] using hsum
    obtain ⟨y, hy, hyz⟩ := hlift z hz hsum'
    rw [hut_img] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨x, hx, ?_⟩
    ext i
    have hi := congrFun hyz i
    simpa [coordProj_apply, pMap, hσ_cast] using hi
  · rintro ⟨κ, hloc⟩
    exact zariskiDense_of_localTorusDensitySumSq κ hV_closed hV_irr hV_dim hloc

/-- Discrepancy counterexample for Proposition 3.5 (`tori.tex:545-556`): the reducible algebraic
curve `V = {z ∈ ℂ² | z 0 = z 1} ∪ {z ∈ ℂ² | z 1 = 2}` (defined over `ℚ`) has complex dimension `1`
and dominant projection onto the first coordinate, and satisfies formula `(3.1)` at `x₀ = (1, 1)`,
yet `V ∩ 𝕊₁²` is not Zariski dense in `V`. -/
theorem prop_3_5_reducible_unrepaired_counterexample :
    ∃ V : Set (Fin 2 → ℂ),
      IsAlgebraicVariety V ∧
      complexDim V = (1 : WithBot ℕ∞) ∧
      IsDominantProj V (Fin.castLE (by omega : 1 ≤ 2)) ∧
      localTorusDensityCond (by omega : 1 ≤ 2) V ∧
      ¬ ZariskiDenseIn (V ∩ unitTorus 2) V := by
  let V : Set (Fin 2 → ℂ) := {z | z 0 = z 1} ∪ {z | z 1 = 2}
  let q : MvPolynomial (Fin 2) ℂ :=
    (MvPolynomial.X 0 - MvPolynomial.X 1) * (MvPolynomial.X 1 - 2)
  have hq_ne0 : q ≠ 0 := fun h0 ↦ by
    have hc := congrArg (MvPolynomial.eval (![(0 : ℂ), 1])) h0
    norm_num [q] at hc
  have hV_zl : V = MvPolynomial.zeroLocus ℂ (Ideal.span {q}) := by
    ext z
    simp only [V, q, Set.mem_union, Set.mem_ofPred_eq, MvPolynomial.mem_zeroLocus_iff,
      Ideal.mem_span_singleton, MvPolynomial.aeval_eq_eval]
    constructor
    · intro hz r ⟨s, hs⟩
      rw [hs, map_mul, map_mul, map_sub, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X,
        map_ofNat]
      rcases hz with h01 | h12
      · rw [h01, sub_self, zero_mul, zero_mul]
      · rw [h12, sub_self, mul_zero, zero_mul]
    · intro hz
      have h0 := hz q ⟨1, (mul_one q).symm⟩
      simp only [q, map_mul, map_sub, MvPolynomial.eval_X, map_ofNat, mul_eq_zero,
        sub_eq_zero] at h0
      exact h0
  have hV_cl : IsAlgebraicVariety V := by
    rw [isAlgebraicVariety_def, hV_zl]
    exact isClosed_affineZariski_zeroLocus _
  have hV_dim : complexDim V = (1 : WithBot ℕ∞) := by
    have hlt2 : complexDim V < (2 : WithBot ℕ∞) := by
      rw [complexDim_def, hV_zl]
      exact topologicalKrullDim_zeroLocus_singleton_lt hq_ne0
    let _ : TopologicalSpace (Fin 2 → ℂ) := affineZariskiTopology ℂ (Fin 2)
    have _ : T1Space (Fin 2 → ℂ) := t1Space_affineZariski
    let L : Set (Fin 2 → ℂ) := {z | z 0 = z 1}
    let polyL : Fin 2 → MvPolynomial (Fin 1) ℂ := ![MvPolynomial.X 0, MvPolynomial.X 0]
    have hL_zl :
        L = MvPolynomial.zeroLocus ℂ
          (Ideal.span ({MvPolynomial.X 0 - MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℂ))) := by
      ext z
      simp only [L, Set.mem_ofPred_eq, MvPolynomial.mem_zeroLocus_iff, Ideal.mem_span_singleton,
        MvPolynomial.aeval_eq_eval]
      exact ⟨fun h r ⟨s, hs⟩ ↦ by
          rw [hs, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X, h, sub_self,
            zero_mul],
        fun h ↦ sub_eq_zero.1 (by
          simpa using h (MvPolynomial.X 0 - MvPolynomial.X 1) ⟨1, (mul_one _).symm⟩)⟩
    have hL_cl : IsClosed L := hL_zl ▸ isClosed_affineZariski_zeroLocus _
    have hL_img : L =
        (fun t : Fin 1 → ℂ ↦ fun j : Fin 2 ↦ MvPolynomial.aeval t (polyL j)) '' Set.univ := by
      ext z; simp only [L, polyL, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
      exact ⟨fun hz ↦ ⟨fun _ ↦ z 0, by ext j; fin_cases j <;> simp [hz]⟩,
        fun ⟨t, ht⟩ ↦ by subst ht; simp⟩
    have htop1 : ((⊤ : Submodule ℂ (Fin 1 → ℂ)) : Set (Fin 1 → ℂ)) = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ trivial
    have huniv1_irr : @IsIrreducible (Fin 1 → ℂ) (affineZariskiTopology ℂ (Fin 1)) Set.univ :=
      htop1 ▸ isIrreducible_affineZariski_submodule (⊤ : Submodule ℂ (Fin 1 → ℂ))
    have hL_irr : IsIrreducible L :=
      hL_img ▸ isIrreducible_affineZariski_image_poly polyL huniv1_irr
    have hL_sub_irr : IsIrreducible (Subtype.val ⁻¹' L : Set {x // x ∈ V}) := by
      rcases hL_irr with ⟨⟨x₀, hx₀⟩, hpre⟩
      refine ⟨⟨⟨x₀, Or.inl hx₀⟩, hx₀⟩,
        fun U₁ U₂ hU₁ hU₂ ⟨a₁, ha₁L, ha₁U⟩ ⟨a₂, ha₂L, ha₂U⟩ ↦ ?_⟩
      obtain ⟨O₁, hO₁, rfl⟩ := isOpen_induced_iff.1 hU₁
      obtain ⟨O₂, hO₂, rfl⟩ := isOpen_induced_iff.1 hU₂
      obtain ⟨x, hxL, hxO₁, hxO₂⟩ :=
        hpre O₁ O₂ hO₁ hO₂ ⟨a₁.1, ha₁L, ha₁U⟩ ⟨a₂.1, ha₂L, ha₂U⟩
      exact ⟨⟨x, Or.inl hxL⟩, hxL, hxO₁, hxO₂⟩
    let p₀ : {x // x ∈ V} := ⟨![0, 0], Or.inl rfl⟩
    let p₁ : {x // x ∈ V} := ⟨![1, 1], Or.inl rfl⟩
    let C₀ : TopologicalSpace.IrreducibleCloseds {x // x ∈ V} :=
      ⟨{p₀}, isIrreducible_singleton, isClosed_singleton⟩
    let C₁ : TopologicalSpace.IrreducibleCloseds {x // x ∈ V} :=
      ⟨Subtype.val ⁻¹' L, hL_sub_irr, hL_cl.preimage continuous_subtype_val⟩
    have hlt_C : C₀ < C₁ := lt_of_le_of_ne
      (fun x hx ↦ by rw [Set.mem_singleton_iff.1 hx]; exact rfl)
      (fun heq ↦ by
        have hp1 : p₁ ∈ (C₀ : Set {x // x ∈ V}) := heq.symm ▸ (show p₁.1 ∈ L from rfl)
        have h01 := congrArg (fun u : {x // x ∈ V} ↦ u.1 0) (Set.mem_singleton_iff.1 hp1)
        norm_num [p₀, p₁] at h01)
    have hge1 : (1 : WithBot ℕ∞) ≤ complexDim V := by
      rw [complexDim_def, topologicalKrullDim]
      exact Order.le_krullDim_iff.2 ⟨⟨1, ![C₀, C₁], fun i ↦ by fin_cases i; exact hlt_C⟩, rfl⟩
    obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 (fun hb : complexDim V = ⊥ ↦ by
      rw [hb] at hge1; exact not_le_of_gt (WithBot.bot_lt_coe (1 : ℕ∞)) hge1)
    rw [← ha] at hlt2 hge1 ⊢
    have hatop : a ≠ ⊤ := fun ht ↦ by
      rw [ht] at hlt2; exact not_lt_of_ge (le_top : (2 : ℕ∞) ≤ ⊤) (WithBot.coe_lt_coe.1 hlt2)
    obtain ⟨m, rfl⟩ := WithTop.ne_top_iff_exists.1 hatop
    have hm1 : 1 ≤ m := ENat.natCast_le_natCast.1 (WithBot.coe_le_coe.1 hge1)
    have hm2 : m < 2 := ENat.natCast_lt_natCast.1 (WithBot.coe_lt_coe.1 hlt2)
    have hm_eq : m = 1 := by omega
    subst hm_eq; rfl
  have hdom : IsDominantProj V (Fin.castLE (by omega : 1 ≤ 2)) := by
    rw [isDominantProj_def]
    have hsurj : coordProj (Fin.castLE (by omega : 1 ≤ 2)) '' V = Set.univ := by
      ext u; simp only [Set.mem_image, Set.mem_univ, iff_true]
      exact ⟨![u 0, u 0], Or.inl rfl, funext fun i ↦ by fin_cases i; simp [coordProj_apply]⟩
    rw [hsurj, MvPolynomial.zariskiClosure_apply, MvPolynomial.vanishingIdeal_univ,
      MvPolynomial.zeroLocus_bot, Set.top_eq_univ]
  have hloc : localTorusDensityCond (by omega : 1 ≤ 2) V := by
    refine ⟨![1, 1], ⟨Or.inl rfl, mem_unitTorus_iff.2 fun k ↦ by
      fin_cases k <;> exact one_mem_unitCircle⟩, 1, one_pos, fun z hzT _ ↦ ?_⟩
    refine ⟨z, hzT, Or.inl ?_⟩
    have h0 : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := rfl
    have h1 : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := rfl
    change (Fin.append z z) 0 = (Fin.append z z) 1
    rw [h0, h1, Fin.append_left, Fin.append_right]
  have hnot_zd : ¬ ZariskiDenseIn (V ∩ unitTorus 2) V := fun hzd ↦ by
    have hvan := (zariskiDenseIn_iff.1 hzd).2 (MvPolynomial.X 0 - MvPolynomial.X 1)
      (fun p ⟨hpV, hpT⟩ ↦ by
        rcases hpV with h01 | h12
        · change p 0 = p 1 at h01
          simp [h01]
        · exfalso
          change p 1 = 2 at h12
          have hn1 : ‖p 1‖ = 1 := mem_unitCircle_iff.1 ((mem_unitTorus_iff.1 hpT) 1)
          rw [h12] at hn1
          norm_num at hn1)
      ![0, 2] (Or.inr rfl)
    norm_num at hvan
  exact ⟨V, hV_cl, hV_dim, hdom, hloc, hnot_zd⟩

/-- Repaired Proposition 3.5 for arbitrary (possibly reducible) algebraic varieties `V ⊆ ℂ^n`:
given an irredundant decomposition `V = ⋃₀ S` into irreducible components `W ∈ S` of dimensions
`d W hW` (which always exists by `exists_irreducible_decomposition_of_variety`), `V ∩ 𝕊₁^n` is
Zariski dense in `V` iff formula `(3.1)` holds on every component `W ∈ S`. -/
theorem proposition_3_5_reducible_components {n : ℕ} {V : Set (Fin n → ℂ)}
    {S : Set (Set (Fin n → ℂ))} (hSf : S.Finite)
    (hSc : ∀ W ∈ S, IsAlgebraicVariety W) (hSi : ∀ W ∈ S, IsIrreducibleVariety W)
    (hSa : IsAntichain (· ⊆ ·) S) (hV_eq : V = ⋃₀ S)
    (d : ∀ W ∈ S, ℕ) (hd : ∀ W (hW : W ∈ S), complexDim W = (d W hW : WithBot ℕ∞)) :
    ZariskiDenseIn (V ∩ unitTorus n) V ↔
      ∀ W (hW : W ∈ S), ∃ κ : Fin (d W hW) ↪ Fin n, localTorusDensitySumSqCond κ W := by
  constructor
  · intro hzd W hW
    have hzdW := zariskiDenseIn_components_of_antichain hSf hSc hSi hSa hV_eq hzd W hW
    exact (proposition_3_5_coordFree (hSc W hW) (hSi W hW) (hd W hW)).1 hzdW
  · intro hall
    rw [zariskiDenseIn_def]
    refine ⟨Set.inter_subset_left, fun x hxV ↦ ?_⟩
    rw [hV_eq, Set.mem_sUnion] at hxV
    obtain ⟨W, hW, hxW⟩ := hxV
    have hzdW : ZariskiDenseIn (W ∩ unitTorus n) W :=
      (proposition_3_5_coordFree (hSc W hW) (hSi W hW) (hd W hW)).2 (hall W hW)
    have hsub : W ∩ unitTorus n ⊆ V ∩ unitTorus n :=
      Set.inter_subset_inter_left _ (hV_eq ▸ Set.subset_sUnion_of_mem hW)
    exact (MvPolynomial.zariskiClosure ℂ).monotone hsub
      ((zariskiDenseIn_def (W ∩ unitTorus n) W ▸ hzdW).2 hxW)

end GeometricCriterion


end Papers.arxiv_2409_12867

end
