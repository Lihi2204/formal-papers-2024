module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v2), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Discrete Torus-Shift `L¹` Modulus of Continuity (`arXiv:2410.15187v2`)

Derives an `O(T⁻¹)` discrete `L¹` torus-shift bound on the angular Fourier grid `F_T^k` from
`HasDiscretizationRate g` (`\eqref{eq:g-cond}`) and `IsBoundedOnTorus g` by averaging step
approximations across dyadic scales `S ∈ [4T, 8T)`. Used in `VarianceRate` to establish the
`O(T⁻²)` remainder bound in Proposition 2 for all orders `k ≥ 1`.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section DiscretizationShiftBound

private noncomputable abbrev fGrid (T k : ℕ) : Finset (Fin k → ℝ) :=
  Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T

/-- Centered torus grid shift by `a` steps of size `2π / T`. -/
noncomputable def gridShiftStep (T : ℕ) (a : ℤ) (θ : ℝ) : ℝ :=
  torusMod2Pi (θ + (a : ℝ) * (2 * Real.pi / (T : ℝ)))

theorem gridShiftStep_def (T : ℕ) (a : ℤ) (θ : ℝ) :
    gridShiftStep T a θ = torusMod2Pi (θ + (a : ℝ) * (2 * Real.pi / (T : ℝ))) := rfl

private noncomputable def gridShiftCoord (T : ℕ) {k : ℕ} (j₀ : Fin k) (a : ℤ)
    (x : Fin k → ℝ) : Fin k → ℝ :=
  Function.update x j₀ (gridShiftStep T a (x j₀))

/-- Coordinatewise centered torus grid shift by `a : Fin k → ℤ`. -/
noncomputable def gridShiftVec (T : ℕ) {k : ℕ} (a : Fin k → ℤ)
    (x : Fin k → ℝ) : Fin k → ℝ :=
  fun j ↦ gridShiftStep T (a j) (x j)

lemma gridShiftStep_mem_angularFourierGrid {T : ℕ} (hT : 1 ≤ T) (a : ℤ) {θ : ℝ}
    (hθ : θ ∈ angularFourierGrid T) : gridShiftStep T a θ ∈ angularFourierGrid T := by
  obtain ⟨_, ℓ, rfl⟩ := (mem_angularFourierGrid_iff hT).mp hθ
  have hEq : angularFourierFreq T ℓ + (a : ℝ) * (2 * Real.pi / (T : ℝ)) =
      angularFourierFreq T (ℓ + a) := by
    simp only [angularFourierFreq_def, Int.cast_add]; ring
  rw [gridShiftStep, hEq]
  exact torusMod2Pi_mem_angularFourierGrid hT (ℓ + a)

lemma gridShiftStep_add (T : ℕ) (a b : ℤ) (θ : ℝ) :
    gridShiftStep T b (gridShiftStep T a θ) = gridShiftStep T (a + b) θ := by
  obtain ⟨q, hq⟩ := exists_int_sub_torusMod2Pi (θ + (a : ℝ) * (2 * Real.pi / (T : ℝ)))
  have h1 : gridShiftStep T a θ + (b : ℝ) * (2 * Real.pi / (T : ℝ)) =
      (θ + ((a + b : ℤ) : ℝ) * (2 * Real.pi / (T : ℝ))) + 2 * Real.pi * ((-q : ℤ) : ℝ) := by
    dsimp only [gridShiftStep]; push_cast; linarith
  rw [gridShiftStep, h1, torusMod2Pi_add_two_pi_int]; rfl

lemma gridShiftStep_zero {T : ℕ} (hT : 1 ≤ T) {θ : ℝ} (hθ : θ ∈ angularFourierGrid T) :
    gridShiftStep T 0 θ = θ := by
  simp only [gridShiftStep, Int.cast_zero, zero_mul, add_zero]
  exact torusMod2Pi_eq_self.mpr ((mem_angularFourierGrid_iff hT).mp hθ).1

private lemma gridShiftCoord_mem_fGrid {k T : ℕ} (hT : 1 ≤ T) (j₀ : Fin k) (a : ℤ)
    {x : Fin k → ℝ} (hx : x ∈ fGrid T k) : gridShiftCoord T j₀ a x ∈ fGrid T k :=
  Fintype.mem_piFinset.mpr fun j ↦ by
    by_cases h : j = j₀
    · subst h; simp only [gridShiftCoord, Function.update_self]
      exact gridShiftStep_mem_angularFourierGrid hT a (Fintype.mem_piFinset.mp hx j)
    · simp only [gridShiftCoord, Function.update_of_ne h]
      exact Fintype.mem_piFinset.mp hx j

private lemma gridShiftCoord_bij {k T : ℕ} (hT : 1 ≤ T) (j₀ : Fin k) (a : ℤ) :
    Set.BijOn (gridShiftCoord T j₀ a) (fGrid T k : Set (Fin k → ℝ))
      (fGrid T k : Set (Fin k → ℝ)) := by
  refine ⟨fun x hx ↦ gridShiftCoord_mem_fGrid hT j₀ a hx, fun x hx y hy hxy ↦ ?_,
    fun y hy ↦ ⟨gridShiftCoord T j₀ (-a) y, gridShiftCoord_mem_fGrid hT j₀ (-a) hy, ?_⟩⟩
  · ext j
    by_cases h : j = j₀
    · subst h
      have hj := congrFun hxy j
      simp only [gridShiftCoord, Function.update_self] at hj
      have h1 := congrArg (gridShiftStep T (-a)) hj
      rwa [gridShiftStep_add, gridShiftStep_add, add_neg_cancel,
        gridShiftStep_zero hT (Fintype.mem_piFinset.mp hx j),
        gridShiftStep_zero hT (Fintype.mem_piFinset.mp hy j)] at h1
    · have hj := congrFun hxy j
      simpa only [gridShiftCoord, Function.update_of_ne h] using hj
  · ext j
    by_cases h : j = j₀
    · subst h
      simp only [gridShiftCoord, Function.update_self, gridShiftStep_add, neg_add_cancel]
      exact gridShiftStep_zero hT (Fintype.mem_piFinset.mp hy j)
    · simp [gridShiftCoord, h]

private lemma card_goodScale_ge {T : ℕ} (hT : 4 ≤ T) {a : ℤ} (ha : a % (T : ℤ) ≠ 0) :
    T ≤ ((Finset.Ico (4 * T) (8 * T)).filter fun S : ℕ ↦
      (T : ℤ) ≤ 4 * ((a * (S : ℤ)) % (T : ℤ)) ∧
        4 * ((a * (S : ℤ)) % (T : ℤ)) ≤ 3 * (T : ℤ)).card := by
  let P (S : ℕ) : Prop :=
    (T : ℤ) ≤ 4 * ((a * (S : ℤ)) % (T : ℤ)) ∧ 4 * ((a * (S : ℤ)) % (T : ℤ)) ≤ 3 * (T : ℤ)
  have hP_per (S : ℕ) : P (S + T) ↔ P S := by
    have hmod : (a * ((S + T : ℕ) : ℤ)) % (T : ℤ) = (a * (S : ℤ)) % (T : ℤ) := by
      push_cast; rw [mul_add, Int.add_mul_emod_self_right]
    simp only [P, hmod]
  let block (b : ℕ) := (Finset.Ico (4 * T + b * T) (4 * T + (b + 1) * T)).filter P
  have hcard_block (b : ℕ) : (block b).card = ((Finset.range T).filter P).card := by
    refine Finset.card_bij (fun S _ ↦ S - (4 * T + b * T)) (fun S hS ↦ ?_)
      (fun S₁ h₁ S₂ h₂ hEq ↦ by
        have h1 := (Finset.mem_Ico.mp (mem_filter.mp h₁).1).1
        have h2 := (Finset.mem_Ico.mp (mem_filter.mp h₂).1).1
        omega)
      (fun r hr ↦ ?_)
    · obtain ⟨hI, hP⟩ := mem_filter.mp hS
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hI
      have hhi' : S < 4 * T + b * T + T := by linarith [show (b + 1) * T = b * T + T by ring]
      refine mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have hmod : (a * ((S - (4 * T + b * T) : ℕ) : ℤ)) % (T : ℤ) = (a * (S : ℤ)) % (T : ℤ) := by
        have hS_eq : (S : ℤ) = ((S - (4 * T + b * T) : ℕ) : ℤ) + ((4 + b : ℕ) : ℤ) * (T : ℤ) := by
          have hsub : (S - (4 * T + b * T) : ℕ) + (4 * T + b * T) = S := Nat.sub_add_cancel hlo
          have hsubZ : ((S - (4 * T + b * T) : ℕ) : ℤ) + ((4 * T + b * T : ℕ) : ℤ) = (S : ℤ) := by
            exact_mod_cast hsub
          push_cast at hsubZ ⊢; linarith
        rw [hS_eq, mul_add, ← mul_assoc, Int.add_mul_emod_self_right]
      simpa only [P, hmod] using hP
    · obtain ⟨hrR, hPr⟩ := mem_filter.mp hr
      have hrlt := Finset.mem_range.mp hrR
      have hhi' : 4 * T + b * T + r < 4 * T + (b + 1) * T := by
        linarith [show (b + 1) * T = b * T + T by ring]
      refine ⟨4 * T + b * T + r, mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hhi'⟩, ?_⟩,
        by omega⟩
      have hmod : (a * ((4 * T + b * T + r : ℕ) : ℤ)) % (T : ℤ) = (a * (r : ℤ)) % (T : ℤ) := by
        have hEq : ((4 * T + b * T + r : ℕ) : ℤ) = (r : ℤ) + ((4 + b : ℕ) : ℤ) * (T : ℤ) := by
          push_cast; ring
        rw [hEq, mul_add, ← mul_assoc, Int.add_mul_emod_self_right]
      simpa only [P, hmod] using hPr
  have h4blocks : 4 * ((Finset.range T).filter P).card ≤
      ((Finset.Ico (4 * T) (8 * T)).filter P).card := by
    have hdisj : Set.PairwiseDisjoint (Finset.range 4 : Set ℕ) block := fun b₁ _ b₂ _ hne ↦
      Finset.disjoint_left.mpr fun S h₁ h₂ ↦ by
        have h1 := Finset.mem_Ico.mp (mem_filter.mp h₁).1
        have h2 := Finset.mem_Ico.mp (mem_filter.mp h₂).1
        rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    have hsub : (Finset.range 4).biUnion block ⊆ (Finset.Ico (4 * T) (8 * T)).filter P := by
      intro S hS
      obtain ⟨b, hb, hSb⟩ := Finset.mem_biUnion.mp hS
      have hblt := Finset.mem_range.mp hb
      obtain ⟨hI, hPS⟩ := mem_filter.mp hSb
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hI
      exact mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩, hPS⟩
    calc 4 * ((Finset.range T).filter P).card
        = ∑ b ∈ Finset.range 4, (block b).card := by
            simp_rw [hcard_block]; simp [Finset.sum_const]
      _ = ((Finset.range 4).biUnion block).card := (Finset.card_biUnion hdisj).symm
      _ ≤ ((Finset.Ico (4 * T) (8 * T)).filter P).card := Finset.card_le_card hsub
  -- Count on `Finset.range T`: fiber over `ZMod T` using `d = gcd(a.natAbs, T)`.
  let d : ℕ := Nat.gcd a.natAbs T
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  have hd_dvd_T : d ∣ T := Nat.gcd_dvd_right _ _
  have hd_dvd_a : (d : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  let q : ℕ := T / d
  have hdq : d * q = T := Nat.mul_div_cancel' hd_dvd_T
  have hq_ge2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q = 1 := by
      have : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_T) hd_pos
      omega
    have hdT : d = T := by nlinarith
    have hTa : (T : ℤ) ∣ a := hdT ▸ hd_dvd_a
    exact ha (Int.emod_eq_zero_of_dvd hTa)
  -- On `range T`, `(a * S) % T = k * d` for `d` values of `S` for each `k ∈ range q`.
  let goodK : Finset ℕ := (Finset.range q).filter fun k : ℕ ↦ q ≤ 4 * k ∧ 4 * k ≤ 3 * q
  have hgoodK_card : q ≤ 4 * goodK.card := by
    have hsub : Finset.Icc ((q + 3) / 4) (3 * q / 4) ⊆ goodK := fun k hk ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
      exact mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle; omega
  have hfib_ge (k : ℕ) (hk : k ∈ goodK) :
      d ≤ ((Finset.range T).filter fun S : ℕ ↦ (a * (S : ℤ)) % (T : ℤ) = (k * d : ℕ)).card := by
    have hklt : k < q := Finset.mem_range.mp (mem_filter.mp hk).1
    obtain ⟨a', ha'⟩ := hd_dvd_a
    have hcop : Nat.Coprime a'.natAbs q := by
      have h1 : d * Nat.gcd a'.natAbs q = d := by
        calc d * Nat.gcd a'.natAbs q
            = Nat.gcd (d * a'.natAbs) (d * q) := (Nat.gcd_mul_left d a'.natAbs q).symm
          _ = Nat.gcd a.natAbs T := by
              rw [hdq, ha', Int.natAbs_mul, Int.natAbs_natCast]
          _ = d := rfl
      exact Nat.eq_of_mul_eq_mul_left hd_pos (h1.trans (mul_one d).symm)
    -- Find `s₀ < q` with `(a' * s₀) % q = k`.
    have hinv : ∃ s₀ : ℕ, s₀ < q ∧ (a' * (s₀ : ℤ)) % (q : ℤ) = (k : ℤ) := by
      have hcg : IsCoprime a' (q : ℤ) := by
        have hnat : IsCoprime (a'.natAbs : ℤ) (q : ℤ) := hcop.isCoprime
        rcases Int.natAbs_eq a' with h | h
        · exact h.symm ▸ hnat
        · obtain ⟨u, v, huv⟩ := hnat
          exact ⟨-u, v, by rw [h]; linarith⟩
      obtain ⟨u, v, huv⟩ := hcg
      let s₀ : ℕ := ((u * (k : ℤ)) % (q : ℤ)).toNat
      have hmod_nn : 0 ≤ (u * (k : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by omega)
      have hmod_lt : (u * (k : ℤ)) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hs₀_cast : (s₀ : ℤ) = (u * (k : ℤ)) % (q : ℤ) := Int.toNat_of_nonneg hmod_nn
      refine ⟨s₀, by omega, ?_⟩
      have h1 : (a' * (s₀ : ℤ)) % (q : ℤ) = (a' * (u * (k : ℤ))) % (q : ℤ) := by
        rw [hs₀_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have h2 : a' * (u * (k : ℤ)) = (k : ℤ) + (-v * (k : ℤ)) * (q : ℤ) := by
        have : a' * u = 1 - v * (q : ℤ) := by linarith
        calc a' * (u * (k : ℤ)) = (a' * u) * (k : ℤ) := by ring
          _ = (1 - v * (q : ℤ)) * (k : ℤ) := by rw [this]
          _ = (k : ℤ) + (-v * (k : ℤ)) * (q : ℤ) := by ring
      rw [h1, h2, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    obtain ⟨s₀, hs₀lt, hs₀⟩ := hinv
    let img := (Finset.range d).image fun j : ℕ ↦ s₀ + j * q
    have hinj : Set.InjOn (fun j : ℕ ↦ s₀ + j * q) (Finset.range d : Set ℕ) :=
      fun j₁ _ j₂ _ hEq ↦ Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) (Nat.add_left_cancel hEq)
    have hsub : img ⊆ (Finset.range T).filter fun S : ℕ ↦
        (a * (S : ℤ)) % (T : ℤ) = (k * d : ℕ) := fun S hS ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hS
      have hjlt := Finset.mem_range.mp hj
      refine mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), ?_⟩
      have hEq : a * ((s₀ + j * q : ℕ) : ℤ) =
          (d : ℤ) * (a' * (s₀ : ℤ)) + (a' * (j : ℤ)) * (T : ℤ) := by
        rw [ha', ← hdq]; push_cast; ring
      have hT_eq : (T : ℤ) = (d : ℤ) * (q : ℤ) := by exact_mod_cast hdq.symm
      have hdecomp : (d : ℤ) * (a' * (s₀ : ℤ)) =
          ((k * d : ℕ) : ℤ) + ((a' * (s₀ : ℤ)) / (q : ℤ)) * (T : ℤ) := by
        have hqdiv := Int.emod_add_mul_ediv (a' * (s₀ : ℤ)) (q : ℤ)
        rw [hs₀] at hqdiv
        rw [hT_eq]; push_cast; nlinarith
      rw [hEq, Int.add_mul_emod_self_right, hdecomp, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by positivity) (by
          have : k * d < T := by nlinarith
          exact_mod_cast this)]
    calc d = (Finset.range d).card := (Finset.card_range d).symm
      _ = img.card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hrange_ge : d * goodK.card ≤ ((Finset.range T).filter P).card := by
    let fib (k : ℕ) := (Finset.range T).filter fun S : ℕ ↦ (a * (S : ℤ)) % (T : ℤ) = (k * d : ℕ)
    have hdisj : Set.PairwiseDisjoint (goodK : Set ℕ) fib := fun k₁ _ k₂ _ hne ↦
      Finset.disjoint_left.mpr fun S h₁ h₂ ↦ by
        have e1 := (mem_filter.mp h₁).2
        have e2 := (mem_filter.mp h₂).2
        have : ((k₁ * d : ℕ) : ℤ) = ((k₂ * d : ℕ) : ℤ) := e1.symm.trans e2
        exact hne (Nat.eq_of_mul_eq_mul_right hd_pos (Int.ofNat.inj this))
    have hsub : goodK.biUnion fib ⊆ (Finset.range T).filter P := fun S hS ↦ by
      obtain ⟨k, hk, hSf⟩ := Finset.mem_biUnion.mp hS
      obtain ⟨hSR, hmod⟩ := mem_filter.mp hSf
      obtain ⟨_, hkq1, hkq2⟩ := mem_filter.mp hk
      refine mem_filter.mpr ⟨hSR, ?_, ?_⟩
      · rw [hmod, ← hdq]; push_cast; nlinarith
      · rw [hmod, ← hdq]; push_cast; nlinarith
    calc d * goodK.card
        = ∑ k ∈ goodK, d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ k ∈ goodK, (fib k).card := Finset.sum_le_sum fun k hk ↦ hfib_ge k hk
      _ = (goodK.biUnion fib).card := (Finset.card_biUnion hdisj).symm
      _ ≤ ((Finset.range T).filter P).card := Finset.card_le_card hsub
  calc T = d * q := hdq.symm
    _ ≤ d * (4 * goodK.card) := Nat.mul_le_mul_left d hgoodK_card
    _ = 4 * (d * goodK.card) := by ring
    _ ≤ 4 * ((Finset.range T).filter P).card := Nat.mul_le_mul_left 4 hrange_ge
    _ ≤ ((Finset.Ico (4 * T) (8 * T)).filter P).card := h4blocks

/-- For fixed dyadic scale `S ∈ [4T, 8T)`, bound the shift difference summed over `goodScale`
grid points by `4 * Cg / T`. -/
private lemma gridShiftCoord_goodScale_sum_le {k T S : ℕ} (hT : 1 ≤ T) (hS_lo : 4 * T ≤ S)
    (hS_hi : S < 8 * T) {g : (Fin k → ℝ) → ℂ} (hb : IsBoundedOnTorus g)
    (hc : IsAEContinuousOnTorus g) {Cg : ℝ} (hCg_nn : 0 ≤ Cg)
    (hCg : ∀ N : ℕ, 1 ≤ N →
      ∫ ω in torusIocBox k, ‖g ω - torusStepApprox N g ω‖ ∂(torusMeasure k) ≤ Cg / (N : ℝ))
    (j₀ : Fin k) (goodGrid : Finset (Fin k → ℝ))
    (idxOf : (Fin k → ℝ) → Fin k → ℤ)
    (hgood_sub : goodGrid ⊆ fGrid T k)
    (hidxOf_eq : ∀ {x : Fin k → ℝ}, x ∈ fGrid T k → ∀ j : Fin k,
      angularFourierFreq T (idxOf x j) = x j)
    (hidxOf_mem : ∀ {x : Fin k → ℝ}, x ∈ fGrid T k → ∀ j : Fin k, idxOf x j ∈ fourierGridIdx T)
    (hne_top : ∀ {x : Fin k → ℝ}, x ∈ goodGrid → ∀ j : Fin k, idxOf x j ≠ ((T / 2 : ℕ) : ℤ))
    (hne_pre : ∀ {x : Fin k → ℝ}, x ∈ goodGrid → idxOf x j₀ ≠ ((T / 2 : ℕ) : ℤ) - 1)
    (hgood_shift_eq : ∀ {x : Fin k → ℝ}, x ∈ goodGrid →
      gridShiftCoord T j₀ 1 x = Function.update x j₀ (x j₀ + 2 * Real.pi / (T : ℝ))) :
    let goodScale (x : Fin k → ℝ) : Prop :=
      (T : ℤ) ≤ 4 * (((idxOf x j₀ + 1) * (S : ℤ)) % (T : ℤ)) ∧
        4 * (((idxOf x j₀ + 1) * (S : ℤ)) % (T : ℤ)) ≤ 3 * (T : ℤ)
    (Real.pi / 16) * (Real.pi / (T : ℝ)) ^ (k - 1) / (T : ℝ) *
      (∑ x ∈ goodGrid.filter goodScale, ‖g (gridShiftCoord T j₀ 1 x) - g x‖) ≤
      4 * Cg / (T : ℝ) := by
  classical
  intro goodScale
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hS1 : 1 ≤ S := by omega
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS1
  let δ : ℝ := Real.pi / (16 * (T : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 2 * Real.pi / (T : ℝ) := by
    dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) hT_pos]; nlinarith [Real.pi_pos]
  let μ := torusMeasure k
  let Q := torusIocBox k
  let shift : (Fin k → ℝ) → (Fin k → ℝ) := fun ω ↦ Function.update ω j₀ (ω j₀ + δ)
  have hshift_eq : shift = fun ω ↦ ω + (Pi.single j₀ δ : Fin k → ℝ) :=
    funext fun ω ↦ funext fun j ↦ by
      by_cases h : j = j₀
      · subst h; simp [shift]
      · simp [shift, h]
  have hshift_mp : MeasurePreserving shift μ μ := by
    have hμ_eq : μ = (volume : Measure (Fin k → ℝ)) := rfl
    rw [hshift_eq, hμ_eq]
    exact measurePreserving_add_right volume (Pi.single j₀ δ : Fin k → ℝ)
  have hshift_emb : MeasurableEmbedding shift := by
    rw [hshift_eq]; exact measurableEmbedding_addRight (Pi.single j₀ δ : Fin k → ℝ)
  let Aset (x : Fin k → ℝ) : Set (Fin k → ℝ) := Set.pi Set.univ fun j ↦
    if j = j₀ then Set.Ioc (x j₀ + 2 * Real.pi / (T : ℝ) - δ) (x j₀ + 2 * Real.pi / (T : ℝ))
    else Set.Ioc (x j + 2 * Real.pi / (S : ℝ)) (x j + 2 * Real.pi / (T : ℝ))
  let Bset (x : Fin k → ℝ) : Set (Fin k → ℝ) := Set.pi Set.univ fun j ↦
    if j = j₀ then Set.Ioc (x j₀ + 2 * Real.pi / (T : ℝ)) (x j₀ + 2 * Real.pi / (T : ℝ) + δ)
    else Set.Ioc (x j + 2 * Real.pi / (S : ℝ)) (x j + 2 * Real.pi / (T : ℝ))
  have hA_meas (x : Fin k → ℝ) : MeasurableSet (Aset x) :=
    MeasurableSet.pi (Set.to_countable _) fun j _ ↦ by split_ifs <;> exact measurableSet_Ioc
  have hB_meas (x : Fin k → ℝ) : MeasurableSet (Bset x) :=
    MeasurableSet.pi (Set.to_countable _) fun j _ ↦ by split_ifs <;> exact measurableSet_Ioc
  have hA_pre (x : Fin k → ℝ) : shift ⁻¹' Bset x = Aset x := by
    ext ω; simp only [Set.mem_preimage, Bset, Aset, Set.mem_pi, Set.mem_univ, forall_const]
    refine forall_congr' fun j ↦ ?_
    by_cases h : j = j₀
    · subst h; simp only [↓reduceIte, shift, Function.update_self, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    · simp [h, shift]
  have hA_sub_cell {x : Fin k → ℝ} (_hx : x ∈ goodGrid) : Aset x ⊆ torusGridCell T x := by
    intro ω hω j
    have hj := hω j trivial
    by_cases h : j = j₀
    · subst h; simp only [↓reduceIte] at hj
      exact ⟨by linarith [hj.1, hδ_lt], hj.2⟩
    · simp only [h, ↓reduceIte] at hj
      exact ⟨by linarith [hj.1, div_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hS_pos], hj.2⟩
  have hB_sub_cell {x : Fin k → ℝ} (hx : x ∈ goodGrid) :
      Bset x ⊆ torusGridCell T (gridShiftCoord T j₀ 1 x) := by
    rw [hgood_shift_eq hx]
    intro ω hω j
    have hj := hω j trivial
    by_cases h : j = j₀
    · subst h; simp only [↓reduceIte] at hj; simp only [Function.update_self]
      exact ⟨hj.1, by linarith [hj.2, hδ_lt]⟩
    · simp only [h, ↓reduceIte] at hj; simp only [Function.update_of_ne h]
      exact ⟨by linarith [hj.1, div_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hS_pos], hj.2⟩
  have hcell_sub_Q {x : Fin k → ℝ} (hx : x ∈ goodGrid) : torusGridCell T x ⊆ Q := by
    have hxG := hgood_sub hx
    intro ω hω j _
    have hℓ_mem := (mem_fourierGridIdx_iff hT).mp (hidxOf_mem hxG j)
    have hnt := hne_top hx j
    have hhi : x j + 2 * Real.pi / (T : ℝ) ≤ Real.pi := by
      rw [← hidxOf_eq hxG j, angularFourierFreq_def, ← add_div, div_le_iff₀ hT_pos]
      have hleZ : 2 * (idxOf x j + 1) ≤ (T : ℤ) := by omega
      have hleR : 2 * ((idxOf x j : ℝ) + 1) ≤ (T : ℝ) := by exact_mod_cast hleZ
      nlinarith [Real.pi_pos]
    have hlo := ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hxG j)).1.1
    exact ⟨hlo.trans (hω j).1, (hω j).2.trans hhi⟩
  have hcell'_sub_Q {x : Fin k → ℝ} (hx : x ∈ goodGrid) :
      torusGridCell T (gridShiftCoord T j₀ 1 x) ⊆ Q := by
    have hxG := hgood_sub hx
    rw [hgood_shift_eq hx]
    intro ω hω j _
    by_cases h : j = j₀
    · subst h
      have hℓ_mem := (mem_fourierGridIdx_iff hT).mp (hidxOf_mem hxG j)
      have hnt := hne_top hx j
      have hnp := hne_pre hx
      have hhi : x j + 2 * Real.pi / (T : ℝ) + 2 * Real.pi / (T : ℝ) ≤ Real.pi := by
        rw [← hidxOf_eq hxG j, angularFourierFreq_def, ← add_div, ← add_div, div_le_iff₀ hT_pos]
        have hleZ : 2 * (idxOf x j + 2) ≤ (T : ℤ) := by omega
        have hleR : 2 * ((idxOf x j : ℝ) + 2) ≤ (T : ℝ) := by exact_mod_cast hleZ
        nlinarith [Real.pi_pos]
      have hlo := ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hxG j)).1.1
      have hj := hω j; simp only [Function.update_self] at hj
      exact ⟨by linarith [hlo, hj.1, div_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hT_pos],
        hj.2.trans hhi⟩
    · have hj := hω j; simp only [Function.update_of_ne h] at hj
      have hℓ_mem := (mem_fourierGridIdx_iff hT).mp (hidxOf_mem hxG j)
      have hnt := hne_top hx j
      have hhi : x j + 2 * Real.pi / (T : ℝ) ≤ Real.pi := by
        rw [← hidxOf_eq hxG j, angularFourierFreq_def, ← add_div, div_le_iff₀ hT_pos]
        have hleZ : 2 * (idxOf x j + 1) ≤ (T : ℤ) := by omega
        have hleR : 2 * ((idxOf x j : ℝ) + 1) ≤ (T : ℝ) := by exact_mod_cast hleZ
        nlinarith [Real.pi_pos]
      have hlo := ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hxG j)).1.1
      exact ⟨hlo.trans hj.1, hj.2.trans hhi⟩
  have hstepS_eq {x : Fin k → ℝ} (hx : x ∈ goodGrid) (hgs : goodScale x) {ω : Fin k → ℝ}
      (hω : ω ∈ Aset x) : torusStepApprox S g (shift ω) = torusStepApprox S g ω := by
    have hxG := hgood_sub hx
    have hℓ_mem := (mem_fourierGridIdx_iff hT).mp (hidxOf_mem hxG j₀)
    have hnt := hne_top hx j₀
    let a : ℤ := idxOf x j₀ + 1
    let r : ℤ := (a * (S : ℤ)) % (T : ℤ)
    let m : ℤ := (a * (S : ℤ)) / (T : ℤ)
    have hdiv : (T : ℤ) * m + r = a * (S : ℤ) := by
      have := Int.emod_add_mul_ediv (a * (S : ℤ)) (T : ℤ); dsimp only [m, r]; linarith
    have hr1 : (T : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast hgs.1
    have hr2 : 4 * (r : ℝ) ≤ 3 * (T : ℝ) := by exact_mod_cast hgs.2
    let y0 : ℝ := angularFourierFreq S m
    have hxp : x j₀ + 2 * Real.pi / (T : ℝ) = angularFourierFreq T a := by
      rw [← hidxOf_eq hxG j₀, angularFourierFreq_def, angularFourierFreq_def]; dsimp only [a]
      push_cast; ring
    have hdiff_y : angularFourierFreq T a - y0 = 2 * Real.pi * (r : ℝ) / ((T : ℝ) * (S : ℝ)) := by
      rw [angularFourierFreq_def, show y0 = 2 * Real.pi * (m : ℝ) / (S : ℝ) from rfl]
      have hdivR : (T : ℝ) * (m : ℝ) + (r : ℝ) = (a : ℝ) * (S : ℝ) := by exact_mod_cast hdiv
      field_simp [hT_pos.ne', hS_pos.ne']; linarith
    have hS_le8 : (S : ℝ) ≤ 8 * (T : ℝ) := by exact_mod_cast hS_hi.le
    have hy_lo : y0 ≤ x j₀ + 2 * Real.pi / (T : ℝ) - δ := by
      rw [hxp]; dsimp only [δ]
      have h1 : 2 * Real.pi * (r : ℝ) / ((T : ℝ) * (S : ℝ)) ≥ Real.pi / (16 * (T : ℝ)) := by
        rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
        have hTS : (T : ℝ) * (S : ℝ) ≤ 8 * (T : ℝ) ^ 2 := by nlinarith
        have h32 : 8 * (T : ℝ) ^ 2 ≤ 32 * (T : ℝ) * (r : ℝ) := by nlinarith
        have : Real.pi * ((T : ℝ) * (S : ℝ)) ≤ Real.pi * (32 * (T : ℝ) * (r : ℝ)) :=
          mul_le_mul_of_nonneg_left (hTS.trans h32) Real.pi_pos.le
        linarith
      linarith [hdiff_y]
    have hy_hi : x j₀ + 2 * Real.pi / (T : ℝ) + δ ≤ y0 + 2 * Real.pi / (S : ℝ) := by
      rw [hxp]; dsimp only [δ]
      have h1 : 2 * Real.pi / (S : ℝ) - 2 * Real.pi * (r : ℝ) / ((T : ℝ) * (S : ℝ)) ≥
          Real.pi / (16 * (T : ℝ)) := by
        rw [ge_iff_le, show 2 * Real.pi / (S : ℝ) - 2 * Real.pi * (r : ℝ) / ((T : ℝ) * (S : ℝ)) =
            2 * Real.pi * ((T : ℝ) - (r : ℝ)) / ((T : ℝ) * (S : ℝ)) by
          field_simp [hT_pos.ne', hS_pos.ne'], div_le_div_iff₀ (by positivity) (by positivity)]
        have hTS : (T : ℝ) * (S : ℝ) ≤ 8 * (T : ℝ) ^ 2 := by nlinarith
        have h32 : 8 * (T : ℝ) ^ 2 ≤ 32 * (T : ℝ) * ((T : ℝ) - (r : ℝ)) := by nlinarith
        have : Real.pi * ((T : ℝ) * (S : ℝ)) ≤
            Real.pi * (32 * (T : ℝ) * ((T : ℝ) - (r : ℝ))) :=
          mul_le_mul_of_nonneg_left (hTS.trans h32) Real.pi_pos.le
        linarith
      linarith [hdiff_y]
    have hy0_mem : y0 ∈ angularFourierGrid S := by
      have hxp_Ioc : angularFourierFreq T a ∈ Set.Ioc (-Real.pi) Real.pi :=
        ((mem_angularFourierGrid_iff hT).mp (angularFourierGrid_def T ▸
          Finset.mem_image_of_mem _ ((mem_fourierGridIdx_iff hT).mpr ⟨by omega, by omega⟩))).1
      have hxp_lo : -Real.pi + 2 * Real.pi / (T : ℝ) < angularFourierFreq T a := by
        have hxlo := ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hxG j₀)).1.1
        linarith [hxp]
      have h4T : 4 * (T : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_lo
      have hstep_le : 2 * Real.pi / (S : ℝ) ≤ 2 * Real.pi / (T : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hT_pos (by linarith)
      have hdiff_le : angularFourierFreq T a - y0 ≤ 2 * Real.pi / (S : ℝ) := by
        rw [hdiff_y, div_le_div_iff₀ (by positivity) hS_pos]
        have h2piS : 0 < 2 * Real.pi * (S : ℝ) := by positivity
        have : (r : ℝ) ≤ (T : ℝ) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left this h2piS.le]
      exact (mem_angularFourierGrid_iff hS1).mpr
        ⟨⟨by linarith, by linarith [hy_lo, hxp, hxp_Ioc.2]⟩, m, rfl⟩
    have hy_other (j : Fin k) (hj : j ≠ j₀) :
        ∃ yj ∈ angularFourierGrid S, ω j ∈ Set.Ioc yj (yj + 2 * Real.pi / (S : ℝ)) := by
      have hωj := hω j trivial; simp only [hj, ↓reduceIte] at hωj
      have hQ := hcell_sub_Q hx (hA_sub_cell hx hω) j trivial
      have hxlo := ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hxG j)).1.1
      have hgt : -Real.pi + 2 * Real.pi / (S : ℝ) < ω j := by linarith [hωj.1, hxlo]
      let lj : ℤ := ⌈ω j * (S : ℝ) / (2 * Real.pi)⌉ - 1
      have hc1 : ω j * (S : ℝ) / (2 * Real.pi) ≤ (lj : ℝ) + 1 := by
        simpa [lj] using Int.le_ceil (ω j * (S : ℝ) / (2 * Real.pi))
      have hc2 : (lj : ℝ) < ω j * (S : ℝ) / (2 * Real.pi) := by
        simp only [lj, Int.cast_sub, Int.cast_one]
        linarith [Int.ceil_lt_add_one (ω j * (S : ℝ) / (2 * Real.pi))]
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have hlt1 : angularFourierFreq S lj < ω j := by
        rw [angularFourierFreq_def, div_lt_iff₀ hS_pos]; linarith [(lt_div_iff₀ h2pi_pos).mp hc2]
      have hle2 : ω j ≤ angularFourierFreq S lj + 2 * Real.pi / (S : ℝ) := by
        rw [angularFourierFreq_def, ← add_div, le_div_iff₀ hS_pos]
        linarith [(div_le_iff₀ h2pi_pos).mp hc1]
      exact ⟨angularFourierFreq S lj, (mem_angularFourierGrid_iff hS1).mpr
        ⟨⟨by linarith, hlt1.le.trans hQ.2⟩, lj, rfl⟩, ⟨hlt1, hle2⟩⟩
    let yVec : Fin k → ℝ := fun j ↦
      if hj : j = j₀ then y0 else (hy_other j hj).choose
    have hyVec_mem : yVec ∈ fGrid S k := Fintype.mem_piFinset.mpr fun j ↦ by
      by_cases hj : j = j₀
      · simp [yVec, hj, hy0_mem]
      · simp only [yVec, hj, ↓reduceDIte]; exact (hy_other j hj).choose_spec.1
    have hω_cell : ω ∈ torusGridCell S yVec := fun j ↦ by
      by_cases hj : j = j₀
      · subst hj; simp only [yVec, ↓reduceDIte]
        have hωj := hω j trivial; simp only [↓reduceIte] at hωj
        exact ⟨lt_of_le_of_lt hy_lo hωj.1, hωj.2.trans (by linarith [hy_hi])⟩
      · simp only [yVec, hj, ↓reduceDIte]; exact (hy_other j hj).choose_spec.2
    have hshift_cell : shift ω ∈ torusGridCell S yVec := fun j ↦ by
      by_cases hj : j = j₀
      · subst hj; simp only [yVec, ↓reduceDIte, shift, Function.update_self]
        have hωj := hω j trivial; simp only [↓reduceIte] at hωj
        exact ⟨lt_of_le_of_lt hy_lo (by linarith [hωj.1]),
          show ω j + δ ≤ y0 + 2 * Real.pi / (S : ℝ) by linarith [hωj.2, hy_hi]⟩
      · simp only [yVec, hj, ↓reduceDIte, shift, Function.update_of_ne hj]
        exact (hy_other j hj).choose_spec.2
    rw [torusStepApprox_eq_of_mem hS1 g hyVec_mem hshift_cell,
      torusStepApprox_eq_of_mem hS1 g hyVec_mem hω_cell]
  have hA_meas_ge (x : Fin k → ℝ) :
      (Real.pi / 16) * (Real.pi / (T : ℝ)) ^ (k - 1) / (T : ℝ) ≤ μ.real (Aset x) := by
    have h4T : 4 * (T : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_lo
    have hstep_sub : Real.pi / (T : ℝ) ≤ 2 * Real.pi / (T : ℝ) - 2 * Real.pi / (S : ℝ) := by
      have h1 : 2 * Real.pi / (S : ℝ) ≤ Real.pi / (T : ℝ) := by
        rw [div_le_div_iff₀ hS_pos hT_pos]; nlinarith [Real.pi_pos]
      have h2 : 2 * Real.pi / (T : ℝ) = Real.pi / (T : ℝ) + Real.pi / (T : ℝ) := by ring
      linarith
    rw [measureReal_def, show μ = Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ) from rfl]
    dsimp only [Aset]
    rw [Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    simp only [↓reduceIte, Real.volume_Ioc, sub_sub_cancel]
    have hprod_eq : (∏ j ∈ Finset.univ.erase j₀,
          (volume : Measure ℝ) (if j = j₀ then Set.Ioc (x j₀ + 2 * Real.pi / (T : ℝ) - δ)
            (x j₀ + 2 * Real.pi / (T : ℝ))
            else Set.Ioc (x j + 2 * Real.pi / (S : ℝ)) (x j + 2 * Real.pi / (T : ℝ)))) =
        (ENNReal.ofReal (2 * Real.pi / (T : ℝ) - 2 * Real.pi / (S : ℝ))) ^ (k - 1) := by
      rw [prod_congr rfl
          (g := fun _ ↦ ENNReal.ofReal (2 * Real.pi / (T : ℝ) - 2 * Real.pi / (S : ℝ)))
          fun j hj ↦ by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_mem_erase hj)), Real.volume_Ioc]
            congr 1; ring]
      simp [card_erase_of_mem]
    have hstep_nn : 0 ≤ 2 * Real.pi / (T : ℝ) - 2 * Real.pi / (S : ℝ) :=
      (by positivity : 0 ≤ Real.pi / (T : ℝ)).trans hstep_sub
    rw [hprod_eq, ← ENNReal.ofReal_pow hstep_nn, ← ENNReal.ofReal_mul hδ_pos.le,
      ENNReal.toReal_ofReal (mul_nonneg hδ_pos.le (pow_nonneg hstep_nn _))]
    have h1 : δ * (Real.pi / (T : ℝ)) ^ (k - 1) ≤
        δ * (2 * Real.pi / (T : ℝ) - 2 * Real.pi / (S : ℝ)) ^ (k - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hstep_sub (k - 1)) hδ_pos.le
    exact le_trans (le_of_eq (by dsimp only [δ]; ring)) h1
  let diffTS : (Fin k → ℝ) → ℝ := fun ω ↦ ‖torusStepApprox T g ω - torusStepApprox S g ω‖
  have hint_TS : IntegrableOn diffTS Q μ :=
    ((integrableOn_torusStepApprox T g).sub (integrableOn_torusStepApprox S g)).norm
  have hx_bound {x : Fin k → ℝ} (hx : x ∈ goodGrid.filter goodScale) :
      (Real.pi / 16) * (Real.pi / (T : ℝ)) ^ (k - 1) / (T : ℝ) *
        ‖g (gridShiftCoord T j₀ 1 x) - g x‖ ≤
      (∫ ω in Aset x, diffTS ω ∂μ) + ∫ ω in Bset x, diffTS ω ∂μ := by
    obtain ⟨hx_good, hgs⟩ := mem_filter.mp hx
    have hxG := hgood_sub hx_good
    have hx'G := gridShiftCoord_mem_fGrid hT j₀ 1 hxG
    have hA_subQ : Aset x ⊆ Q := (hA_sub_cell hx_good).trans (hcell_sub_Q hx_good)
    have hB_subQ : Bset x ⊆ Q := (hB_sub_cell hx_good).trans (hcell'_sub_Q hx_good)
    have hA_fin : μ (Aset x) < ∞ :=
      (measure_mono hA_subQ).trans_lt (torusMeasure_torusIocBox_lt_top k)
    have hpt : ∀ ω ∈ Aset x, ‖g (gridShiftCoord T j₀ 1 x) - g x‖ ≤
        diffTS ω + diffTS (shift ω) := fun ω hω ↦ by
      have hshift_mem : shift ω ∈ Bset x := Set.mem_preimage.mp (by rwa [hA_pre x])
      dsimp only [diffTS]
      rw [torusStepApprox_eq_of_mem hT g hxG (hA_sub_cell hx_good hω),
        torusStepApprox_eq_of_mem hT g hx'G (hB_sub_cell hx_good hshift_mem),
        hstepS_eq hx_good hgs hω]
      calc ‖g (gridShiftCoord T j₀ 1 x) - g x‖
          ≤ ‖g (gridShiftCoord T j₀ 1 x) - torusStepApprox S g ω‖ +
              ‖torusStepApprox S g ω - g x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖g x - torusStepApprox S g ω‖ +
              ‖g (gridShiftCoord T j₀ 1 x) - torusStepApprox S g ω‖ := by
            rw [norm_sub_rev (torusStepApprox S g ω), add_comm]
    have hint_shift : IntegrableOn (fun ω ↦ diffTS (shift ω)) (Aset x) μ := by
      rw [← hA_pre x]
      exact (hshift_mp.integrableOn_comp_preimage hshift_emb).mpr (hint_TS.mono_set hB_subQ)
    have hint_shift_eq :
        ∫ ω in Aset x, diffTS (shift ω) ∂μ = ∫ ω in Bset x, diffTS ω ∂μ := by
      rw [← hA_pre x, hshift_mp.setIntegral_preimage_emb hshift_emb diffTS (Bset x)]
    calc (Real.pi / 16) * (Real.pi / (T : ℝ)) ^ (k - 1) / (T : ℝ) *
          ‖g (gridShiftCoord T j₀ 1 x) - g x‖
        ≤ μ.real (Aset x) * ‖g (gridShiftCoord T j₀ 1 x) - g x‖ :=
          mul_le_mul_of_nonneg_right (hA_meas_ge x) (norm_nonneg _)
      _ = ∫ _ in Aset x, ‖g (gridShiftCoord T j₀ 1 x) - g x‖ ∂μ := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ ω in Aset x, (diffTS ω + diffTS (shift ω)) ∂μ :=
          setIntegral_mono_on (integrableOn_const hA_fin.ne)
            ((hint_TS.mono_set hA_subQ).add hint_shift) (hA_meas x) hpt
      _ = (∫ ω in Aset x, diffTS ω ∂μ) + ∫ ω in Bset x, diffTS ω ∂μ := by
          rw [integral_add (hint_TS.mono_set hA_subQ) hint_shift, hint_shift_eq]
  let G_S := goodGrid.filter goodScale
  have hA_disj : Set.PairwiseDisjoint (G_S : Set (Fin k → ℝ)) Aset := fun x hx y hy hxy ↦ by
    have hx' := mem_filter.mp (Finset.mem_coe.mp hx)
    have hy' := mem_filter.mp (Finset.mem_coe.mp hy)
    exact (pairwiseDisjoint_torusGridCell hT (Finset.mem_coe.mpr (hgood_sub hx'.1))
      (Finset.mem_coe.mpr (hgood_sub hy'.1)) hxy).mono
      (hA_sub_cell hx'.1) (hA_sub_cell hy'.1)
  have hB_disj : Set.PairwiseDisjoint (G_S : Set (Fin k → ℝ)) Bset := fun x hx y hy hxy ↦ by
    have hx' := mem_filter.mp (Finset.mem_coe.mp hx)
    have hy' := mem_filter.mp (Finset.mem_coe.mp hy)
    have hxG := hgood_sub hx'.1
    have hyG := hgood_sub hy'.1
    have hne' : gridShiftCoord T j₀ 1 x ≠ gridShiftCoord T j₀ 1 y := fun hEq ↦
      hxy ((gridShiftCoord_bij hT j₀ 1).injOn hxG hyG hEq)
    exact (pairwiseDisjoint_torusGridCell hT
      (Finset.mem_coe.mpr (gridShiftCoord_mem_fGrid hT j₀ 1 hxG))
      (Finset.mem_coe.mpr (gridShiftCoord_mem_fGrid hT j₀ 1 hyG)) hne').mono
      (hB_sub_cell hx'.1) (hB_sub_cell hy'.1)
  have hsumA_le : (∑ x ∈ G_S, ∫ ω in Aset x, diffTS ω ∂μ) ≤ ∫ ω in Q, diffTS ω ∂μ := by
    rw [← integral_biUnion_finset G_S (fun x _ ↦ hA_meas x) hA_disj
      (fun x hx ↦ hint_TS.mono_set ((hA_sub_cell (mem_filter.mp hx).1).trans
        (hcell_sub_Q (mem_filter.mp hx).1)))]
    exact setIntegral_mono_set hint_TS (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun ω hω ↦ by
        obtain ⟨x, hx, hωx⟩ := Set.mem_iUnion₂.mp hω
        exact (hA_sub_cell (mem_filter.mp hx).1).trans (hcell_sub_Q (mem_filter.mp hx).1) hωx)
  have hsumB_le : (∑ x ∈ G_S, ∫ ω in Bset x, diffTS ω ∂μ) ≤ ∫ ω in Q, diffTS ω ∂μ := by
    rw [← integral_biUnion_finset G_S (fun x _ ↦ hB_meas x) hB_disj
      (fun x hx ↦ hint_TS.mono_set ((hB_sub_cell (mem_filter.mp hx).1).trans
        (hcell'_sub_Q (mem_filter.mp hx).1)))]
    exact setIntegral_mono_set hint_TS (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun ω hω ↦ by
        obtain ⟨x, hx, hωx⟩ := Set.mem_iUnion₂.mp hω
        exact (hB_sub_cell (mem_filter.mp hx).1).trans (hcell'_sub_Q (mem_filter.mp hx).1) hωx)
  have hTS_le : ∫ ω in Q, diffTS ω ∂μ ≤ 2 * Cg / (T : ℝ) := by
    have hg_int := integrableOn_torusIocBox_of_isBoundedOnTorus_isAEContinuousOnTorus hb hc
    have h1 : IntegrableOn (fun ω ↦ ‖g ω - torusStepApprox T g ω‖) Q μ :=
      (hg_int.sub (integrableOn_torusStepApprox T g)).norm
    have h2 : IntegrableOn (fun ω ↦ ‖g ω - torusStepApprox S g ω‖) Q μ :=
      (hg_int.sub (integrableOn_torusStepApprox S g)).norm
    have htri : ∫ ω in Q, diffTS ω ∂μ ≤
        (∫ ω in Q, ‖g ω - torusStepApprox T g ω‖ ∂μ) +
          ∫ ω in Q, ‖g ω - torusStepApprox S g ω‖ ∂μ := by
      rw [← integral_add h1 h2]
      exact setIntegral_mono hint_TS (h1.add h2) fun ω ↦ by
        dsimp only [diffTS]
        calc ‖torusStepApprox T g ω - torusStepApprox S g ω‖
            ≤ ‖torusStepApprox T g ω - g ω‖ + ‖g ω - torusStepApprox S g ω‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖g ω - torusStepApprox T g ω‖ + ‖g ω - torusStepApprox S g ω‖ := by
              rw [norm_sub_rev (torusStepApprox T g ω)]
    have hS_leT : Cg / (S : ℝ) ≤ Cg / (T : ℝ) :=
      div_le_div_of_nonneg_left hCg_nn hT_pos (by exact_mod_cast (show T ≤ S by omega))
    exact htri.trans ((add_le_add (hCg T hT) ((hCg S hS1).trans hS_leT)).trans_eq (by ring))
  rw [mul_sum]
  exact (sum_le_sum fun x hx ↦ hx_bound hx).trans (by
    rw [sum_add_distrib]
    linarith [hsumA_le, hsumB_le, hTS_le, show 4 * Cg / (T : ℝ) = 2 * (2 * Cg / (T : ℝ)) by ring])

/-- Key analytic consequence of `\eqref{eq:g-cond}` (`HasDiscretizationRate g`): for every `k ≥ 1`,
bounded a.e.-continuous weight `g` satisfying `HasDiscretizationRate g`, and coordinate `j₀`, the
discrete `L¹` finite difference along `j₀` on `angularFourierGrid T` is `O(T⁻¹)`. -/
private theorem exists_gridShiftCoord_sum_le {k : ℕ} (hk : 1 ≤ k) {g : (Fin k → ℝ) → ℂ}
    (hb : IsBoundedOnTorus g) (hc : IsAEContinuousOnTorus g) (hrate : HasDiscretizationRate g)
    (j₀ : Fin k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
      (2 * Real.pi / (T : ℝ)) ^ k *
        ∑ x ∈ fGrid T k, ‖g (gridShiftCoord T j₀ 1 x) - g x‖ ≤ C / (T : ℝ) := by
  classical
  obtain ⟨B, hB_nn, hB⟩ := hb.exists_nonneg
  obtain ⟨Cg, hCg_nn, hCg⟩ := hrate
  let C_bad : ℝ := ((k + 2 : ℕ) : ℝ) * (2 * Real.pi) ^ k * (2 * B)
  let C_good : ℝ := 256 * (2 : ℝ) ^ k * Cg
  let C_small : ℝ := 6 * (2 * Real.pi) ^ k * B
  refine ⟨C_small + C_bad + C_good, by positivity, fun T hT ↦ ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hbox_grid {x : Fin k → ℝ} (hx : x ∈ fGrid T k) : x ∈ torusBox k := fun j _ ↦
    Ioc_subset_Icc_self ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hx j)).1
  have hdiff_le_2B {x : Fin k → ℝ} (hx : x ∈ fGrid T k) :
      ‖g (gridShiftCoord T j₀ 1 x) - g x‖ ≤ 2 * B :=
    (norm_sub_le _ _).trans ((add_le_add (hB _ (hbox_grid (gridShiftCoord_mem_fGrid hT j₀ 1 hx)))
      (hB _ (hbox_grid hx))).trans_eq (by ring))
  by_cases hT4 : T < 4
  · have hsum_le : ∑ x ∈ fGrid T k, ‖g (gridShiftCoord T j₀ 1 x) - g x‖ ≤
        (T : ℝ) ^ k * (2 * B) := by
      refine (sum_le_sum fun x hx ↦ hdiff_le_2B hx).trans_eq ?_
      rw [sum_const, nsmul_eq_mul, Fintype.card_piFinset, prod_const, card_univ,
        Fintype.card_fin, card_angularFourierGrid, Nat.cast_pow]
    have h1 : (2 * Real.pi / (T : ℝ)) ^ k *
          ∑ x ∈ fGrid T k, ‖g (gridShiftCoord T j₀ 1 x) - g x‖ ≤ (2 * Real.pi) ^ k * (2 * B) := by
      refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
      rw [div_pow]; field_simp [pow_ne_zero k hT_pos.ne']
    have hT_le3 : (T : ℝ) ≤ 3 := by exact_mod_cast (show T ≤ 3 by omega)
    have h2 : (2 * Real.pi) ^ k * (2 * B) ≤ C_small / (T : ℝ) := by
      rw [le_div_iff₀ hT_pos]; dsimp only [C_small]
      have hnn : 0 ≤ (2 * Real.pi) ^ k * B := mul_nonneg (by positivity) hB_nn
      nlinarith
    have hCbg : 0 ≤ C_bad + C_good := by dsimp only [C_bad, C_good]; positivity
    exact h1.trans (h2.trans (div_le_div_of_nonneg_right (by linarith) hT_pos.le))
  push Not at hT4
  let topFreq : ℝ := angularFourierFreq T ((T / 2 : ℕ) : ℤ)
  let preTopFreq : ℝ := angularFourierFreq T (((T / 2 : ℕ) : ℤ) - 1)
  let negOneFreq : ℝ := angularFourierFreq T (-1)
  let isBad (x : Fin k → ℝ) : Prop :=
    (∃ j : Fin k, x j = topFreq) ∨ x j₀ = negOneFreq ∨ x j₀ = preTopFreq
  let badGrid := (fGrid T k).filter isBad
  let goodGrid := (fGrid T k).filter fun x ↦ ¬ isBad x
  have hsplit : ∑ x ∈ fGrid T k, ‖g (gridShiftCoord T j₀ 1 x) - g x‖ =
      (∑ x ∈ badGrid, ‖g (gridShiftCoord T j₀ 1 x) - g x‖) +
        ∑ x ∈ goodGrid, ‖g (gridShiftCoord T j₀ 1 x) - g x‖ :=
    (sum_filter_add_sum_filter_not (fGrid T k) isBad _).symm
  have hcard_slice (j : Fin k) (v : ℝ) :
      ((fGrid T k).filter fun x ↦ x j = v).card ≤ T ^ (k - 1) := by
    let proj (x : Fin k → ℝ) (i : {i : Fin k // i ≠ j}) : ℝ := x i.1
    have hinj : Set.InjOn proj ↑((fGrid T k).filter fun x ↦ x j = v) := fun x hx y hy hxy ↦ by
      ext i
      by_cases hi : i = j
      · subst hi; exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      · exact congrFun hxy ⟨i, hi⟩
    have himg : ((fGrid T k).filter fun x ↦ x j = v).image proj ⊆
        Fintype.piFinset fun _ : {i : Fin k // i ≠ j} ↦ angularFourierGrid T := fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i.1
    refine (Finset.card_image_of_injOn hinj).symm.trans_le ((Finset.card_le_card himg).trans_eq ?_)
    rw [Fintype.card_piFinset, prod_const, card_univ, card_angularFourierGrid,
      Fintype.card_subtype_compl, Fintype.card_fin]; simp
  have hbad_card : badGrid.card ≤ (k + 2) * T ^ (k - 1) := by
    have hsub : badGrid ⊆
        (Finset.univ.biUnion fun j : Fin k ↦ (fGrid T k).filter fun x ↦ x j = topFreq) ∪
        (((fGrid T k).filter fun x ↦ x j₀ = negOneFreq) ∪
          ((fGrid T k).filter fun x ↦ x j₀ = preTopFreq)) := fun x hx ↦ by
      obtain ⟨hxG, hbx⟩ := mem_filter.mp hx
      rcases hbx with ⟨j, hj⟩ | h1 | h2
      · exact mem_union_left _ (mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨hxG, hj⟩⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hxG, h1⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hxG, h2⟩))
    have h1 : (Finset.univ.biUnion fun j : Fin k ↦
        (fGrid T k).filter fun x ↦ x j = topFreq).card ≤ k * T ^ (k - 1) :=
      card_biUnion_le.trans ((sum_le_sum fun j _ ↦ hcard_slice j topFreq).trans_eq (by simp))
    have h2 : (((fGrid T k).filter fun x ↦ x j₀ = negOneFreq) ∪
        ((fGrid T k).filter fun x ↦ x j₀ = preTopFreq)).card ≤ 2 * T ^ (k - 1) :=
      (Finset.card_union_le _ _).trans ((Nat.add_le_add (hcard_slice j₀ negOneFreq)
        (hcard_slice j₀ preTopFreq)).trans_eq (by ring))
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add h1 h2).trans_eq (by ring)))
  have hbad_bound : (2 * Real.pi / (T : ℝ)) ^ k *
      ∑ x ∈ badGrid, ‖g (gridShiftCoord T j₀ 1 x) - g x‖ ≤ C_bad / (T : ℝ) := by
    have hsum_le : ∑ x ∈ badGrid, ‖g (gridShiftCoord T j₀ 1 x) - g x‖ ≤
        ((k + 2 : ℕ) : ℝ) * (T : ℝ) ^ (k - 1) * (2 * B) := by
      refine (sum_le_sum fun x hx ↦ hdiff_le_2B (mem_filter.mp hx).1).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card) (by positivity)
    refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
    rw [div_pow, show (T : ℝ) ^ k = (T : ℝ) ^ (k - 1) * (T : ℝ) by
      rw [← pow_succ, Nat.sub_add_cancel hk]]
    dsimp only [C_bad]; field_simp [hT_pos.ne', pow_ne_zero (k - 1) hT_pos.ne']
  let idxOf (x : Fin k → ℝ) (j : Fin k) : ℤ :=
    if hx : x ∈ fGrid T k then
      ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hx j)).2.choose
    else 0
  have hidxOf_eq {x : Fin k → ℝ} (hx : x ∈ fGrid T k) (j : Fin k) :
      angularFourierFreq T (idxOf x j) = x j := by
    simp only [idxOf, hx, ↓reduceDIte]
    exact ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hx j)).2.choose_spec.symm
  have hidxOf_mem {x : Fin k → ℝ} (hx : x ∈ fGrid T k) (j : Fin k) :
      idxOf x j ∈ fourierGridIdx T := by
    have hfreq := Fintype.mem_piFinset.mp hx j
    rw [angularFourierGrid_def, Finset.mem_image] at hfreq
    obtain ⟨ℓ, hℓ, hℓ_eq⟩ := hfreq
    have hEq : ℓ = idxOf x j := angularFourierFreq_injective hT (hℓ_eq.trans (hidxOf_eq hx j).symm)
    exact hEq ▸ hℓ
  let goodScale (x : Fin k → ℝ) (S : ℕ) : Prop :=
    (T : ℤ) ≤ 4 * (((idxOf x j₀ + 1) * (S : ℤ)) % (T : ℤ)) ∧
      4 * (((idxOf x j₀ + 1) * (S : ℤ)) % (T : ℤ)) ≤ 3 * (T : ℤ)
  have hgood_shift_eq {x : Fin k → ℝ} (hx : x ∈ goodGrid) :
      gridShiftCoord T j₀ 1 x = Function.update x j₀ (x j₀ + 2 * Real.pi / (T : ℝ)) := by
    obtain ⟨hxG, hnot⟩ := mem_filter.mp hx
    have hℓ_mem := (mem_fourierGridIdx_iff hT).mp (hidxOf_mem hxG j₀)
    have hne_top : idxOf x j₀ ≠ ((T / 2 : ℕ) : ℤ) := fun h ↦
      hnot (Or.inl ⟨j₀, by rw [← hidxOf_eq hxG j₀, h]⟩)
    have hlt_top : 2 * (idxOf x j₀ + 1) ≤ (T : ℤ) := by omega
    have hIoc : x j₀ + 2 * Real.pi / (T : ℝ) ∈ Set.Ioc (-Real.pi) Real.pi := by
      have h1 : x j₀ + 2 * Real.pi / (T : ℝ) = angularFourierFreq T (idxOf x j₀ + 1) := by
        rw [← hidxOf_eq hxG j₀, angularFourierFreq_def, angularFourierFreq_def]; push_cast; ring
      rw [h1]
      exact ((mem_angularFourierGrid_iff hT).mp (angularFourierGrid_def T ▸
        Finset.mem_image_of_mem _ ((mem_fourierGridIdx_iff hT).mpr ⟨by omega, hlt_top⟩))).1
    ext j
    by_cases h : j = j₀
    · subst h
      simp only [gridShiftCoord, gridShiftStep, Function.update_self, Int.cast_one, one_mul]
      exact torusMod2Pi_eq_self.mpr hIoc
    · simp [gridShiftCoord, h]
  have hS_bound (S : ℕ) (hS : S ∈ Finset.Ico (4 * T) (8 * T)) :
      (Real.pi / 16) * (Real.pi / (T : ℝ)) ^ (k - 1) / (T : ℝ) *
        (∑ x ∈ goodGrid.filter fun x ↦ goodScale x S, ‖g (gridShiftCoord T j₀ 1 x) - g x‖) ≤
      4 * Cg / (T : ℝ) :=
    gridShiftCoord_goodScale_sum_le hT (Finset.mem_Ico.mp hS).1 (Finset.mem_Ico.mp hS).2 hb hc
      hCg_nn hCg j₀ goodGrid idxOf (filter_subset _ _) hidxOf_eq hidxOf_mem
      (fun hx j h ↦ (mem_filter.mp hx).2
        (Or.inl ⟨j, by rw [← hidxOf_eq (mem_filter.mp hx).1 j, h]⟩))
      (fun hx h ↦ (mem_filter.mp hx).2
        (Or.inr (Or.inr (by rw [← hidxOf_eq (mem_filter.mp hx).1 j₀, h]))))
      hgood_shift_eq
  -- Sum `hS_bound` over `S ∈ Ico (4 * T) (8 * T)` and swap sums.
  have hgood_bound : (2 * Real.pi / (T : ℝ)) ^ k *
      ∑ x ∈ goodGrid, ‖g (gridShiftCoord T j₀ 1 x) - g x‖ ≤ C_good / (T : ℝ) := by
    have hsumS : ∑ S ∈ Finset.Ico (4 * T) (8 * T),
        ((Real.pi / 16) * (Real.pi / (T : ℝ)) ^ (k - 1) / (T : ℝ) *
          ∑ x ∈ goodGrid.filter fun x ↦ goodScale x S, ‖g (gridShiftCoord T j₀ 1 x) - g x‖) ≤
        16 * Cg := by
      refine (sum_le_sum fun S hS ↦ hS_bound S hS).trans_eq ?_
      rw [sum_const, Nat.card_Ico, show 8 * T - 4 * T = 4 * T by omega, nsmul_eq_mul]
      push_cast; field_simp [hT_pos.ne']; ring
    have hswap : (Real.pi / 16) * (Real.pi / (T : ℝ)) ^ (k - 1) *
        (∑ x ∈ goodGrid, ‖g (gridShiftCoord T j₀ 1 x) - g x‖) ≤
        ∑ S ∈ Finset.Ico (4 * T) (8 * T),
          ((Real.pi / 16) * (Real.pi / (T : ℝ)) ^ (k - 1) / (T : ℝ) *
            ∑ x ∈ goodGrid.filter fun x ↦ goodScale x S, ‖g (gridShiftCoord T j₀ 1 x) - g x‖) := by
      rw [← mul_sum]
      have hcomm : (∑ S ∈ Finset.Ico (4 * T) (8 * T),
            ∑ x ∈ goodGrid.filter fun x ↦ goodScale x S, ‖g (gridShiftCoord T j₀ 1 x) - g x‖) =
          ∑ x ∈ goodGrid, (((Finset.Ico (4 * T) (8 * T)).filter fun S ↦ goodScale x S).card : ℝ) *
            ‖g (gridShiftCoord T j₀ 1 x) - g x‖ := by
        simp_rw [sum_filter]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      rw [hcomm, mul_sum, mul_sum]
      refine sum_le_sum fun x hx ↦ ?_
      obtain ⟨hxG, hnot⟩ := mem_filter.mp hx
      have hℓ_mem := (mem_fourierGridIdx_iff hT).mp (hidxOf_mem hxG j₀)
      have hne_neg1 : idxOf x j₀ ≠ -1 := fun h ↦
        hnot (Or.inr (Or.inl (by rw [← hidxOf_eq hxG j₀, h])))
      have hne_top : idxOf x j₀ ≠ ((T / 2 : ℕ) : ℤ) := fun h ↦
        hnot (Or.inl ⟨j₀, by rw [← hidxOf_eq hxG j₀, h]⟩)
      have ha_mod : (idxOf x j₀ + 1) % (T : ℤ) ≠ 0 := by
        intro h0
        have hdvd := Int.dvd_of_emod_eq_zero h0
        have habs : (idxOf x j₀ + 1).natAbs < T := by omega
        have hpos : 0 < (idxOf x j₀ + 1).natAbs := by omega
        exact absurd (Nat.le_of_dvd hpos (Int.natCast_dvd.mp hdvd)) (by omega)
      have hcnt : (T : ℝ) ≤
          (((Finset.Ico (4 * T) (8 * T)).filter fun S ↦ goodScale x S).card : ℝ) := by
        exact_mod_cast card_goodScale_ge hT4 ha_mod
      calc (Real.pi / 16) * (Real.pi / (T : ℝ)) ^ (k - 1) * ‖g (gridShiftCoord T j₀ 1 x) - g x‖
          = (Real.pi / 16) * (Real.pi / (T : ℝ)) ^ (k - 1) / (T : ℝ) *
              ((T : ℝ) * ‖g (gridShiftCoord T j₀ 1 x) - g x‖) := by
            field_simp [hT_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcnt (norm_nonneg _)) (by positivity)
    have hcomb := hswap.trans hsumS
    have hcoeff : (2 * Real.pi / (T : ℝ)) ^ k =
        (16 * (2 : ℝ) ^ k / (T : ℝ)) * ((Real.pi / 16) * (Real.pi / (T : ℝ)) ^ (k - 1)) := by
      have hpi_pow : (2 * Real.pi / (T : ℝ)) ^ k =
          (2 : ℝ) ^ k * (Real.pi / (T : ℝ)) * (Real.pi / (T : ℝ)) ^ (k - 1) := by
        rw [show 2 * Real.pi / (T : ℝ) = 2 * (Real.pi / (T : ℝ)) by ring, mul_pow,
          show (Real.pi / (T : ℝ)) ^ k = (Real.pi / (T : ℝ)) * (Real.pi / (T : ℝ)) ^ (k - 1) by
            rw [← pow_succ', Nat.sub_add_cancel hk]]; ring
      rw [hpi_pow]; field_simp [hT_pos.ne']
    rw [hcoeff, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hcomb (by positivity)).trans_eq ?_
    dsimp only [C_good]; ring
  rw [hsplit, mul_add]
  refine (add_le_add hbad_bound hgood_bound).trans ?_
  rw [← add_div]
  have hCs_nn : 0 ≤ C_small := by dsimp only [C_small]; positivity
  exact div_le_div_of_nonneg_right (by linarith) hT_pos.le

/-- Telescoped multi-step shift bound on the angular Fourier grid for any shift vector
`a : Fin k → ℤ`. -/
theorem exists_gridShiftVec_sum_le {k : ℕ} (hk : 1 ≤ k) {g : (Fin k → ℝ) → ℂ}
    (hb : IsBoundedOnTorus g) (hc : IsAEContinuousOnTorus g) (hrate : HasDiscretizationRate g)
    (a : Fin k → ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
      (2 * Real.pi / (T : ℝ)) ^ k *
        ∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T),
          ‖g (gridShiftVec T a x) - g x‖ ≤ C / (T : ℝ) := by
  classical
  choose Ccoord hCcoord_nn hCcoord using fun j : Fin k ↦
    exists_gridShiftCoord_sum_le hk hb hc hrate j
  -- Single-coordinate shift by any integer `n : ℤ`.
  have hsingle (j : Fin k) (n : ℤ) (T : ℕ) (hT : 1 ≤ T) :
      (2 * Real.pi / (T : ℝ)) ^ k *
        ∑ x ∈ fGrid T k, ‖g (gridShiftCoord T j n x) - g x‖ ≤
      (n.natAbs : ℝ) * (Ccoord j / (T : ℝ)) := by
    have hnat (m : ℕ) : (2 * Real.pi / (T : ℝ)) ^ k *
        ∑ x ∈ fGrid T k, ‖g (gridShiftCoord T j (m : ℤ) x) - g x‖ ≤
        (m : ℝ) * (Ccoord j / (T : ℝ)) := by
      induction m with
      | zero =>
        have hz : ∀ x ∈ fGrid T k, gridShiftCoord T j 0 x = x := fun x hx ↦ by
          ext i; by_cases hi : i = j
          · subst hi; simp [gridShiftCoord, gridShiftStep_zero hT (Fintype.mem_piFinset.mp hx i)]
          · simp [gridShiftCoord, hi]
        rw [sum_eq_zero fun x hx ↦ by simp only [Nat.cast_zero]; rw [hz x hx, sub_self, norm_zero]]
        simp
      | succ m ih =>
        have hstep_tri (x : Fin k → ℝ) :
            ‖g (gridShiftCoord T j ((m + 1 : ℕ) : ℤ) x) - g x‖ ≤
              ‖g (gridShiftCoord T j 1 (gridShiftCoord T j (m : ℤ) x)) -
                g (gridShiftCoord T j (m : ℤ) x)‖ +
              ‖g (gridShiftCoord T j (m : ℤ) x) - g x‖ := by
          have hcomp : gridShiftCoord T j 1 (gridShiftCoord T j (m : ℤ) x) =
              gridShiftCoord T j ((m + 1 : ℕ) : ℤ) x := by
            ext i; by_cases hi : i = j
            · subst hi; simp [gridShiftCoord, gridShiftStep_add]
            · simp [gridShiftCoord, hi]
          rw [← hcomp]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hshift_eq : ∑ x ∈ fGrid T k,
              ‖g (gridShiftCoord T j 1 (gridShiftCoord T j (m : ℤ) x)) -
                g (gridShiftCoord T j (m : ℤ) x)‖ =
            ∑ y ∈ fGrid T k, ‖g (gridShiftCoord T j 1 y) - g y‖ :=
          Finset.sum_bij (fun x _ ↦ gridShiftCoord T j (m : ℤ) x)
            (fun x hx ↦ gridShiftCoord_mem_fGrid hT j (m : ℤ) hx)
            (fun x hx y hy h ↦ (gridShiftCoord_bij hT j (m : ℤ)).injOn hx hy h)
            (fun y hy ↦
              let ⟨x, hx, hxy⟩ := (gridShiftCoord_bij hT j (m : ℤ)).surjOn hy; ⟨x, hx, hxy⟩)
            (fun _ _ ↦ rfl)
        calc (2 * Real.pi / (T : ℝ)) ^ k *
              ∑ x ∈ fGrid T k, ‖g (gridShiftCoord T j ((m + 1 : ℕ) : ℤ) x) - g x‖
            ≤ (2 * Real.pi / (T : ℝ)) ^ k *
                ((∑ x ∈ fGrid T k, ‖g (gridShiftCoord T j 1 (gridShiftCoord T j (m : ℤ) x)) -
                  g (gridShiftCoord T j (m : ℤ) x)‖) +
                ∑ x ∈ fGrid T k, ‖g (gridShiftCoord T j (m : ℤ) x) - g x‖) := by
              rw [← sum_add_distrib]
              exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ hstep_tri x) (by positivity)
          _ = (2 * Real.pi / (T : ℝ)) ^ k * ∑ y ∈ fGrid T k, ‖g (gridShiftCoord T j 1 y) - g y‖ +
                (2 * Real.pi / (T : ℝ)) ^ k *
                  ∑ x ∈ fGrid T k, ‖g (gridShiftCoord T j (m : ℤ) x) - g x‖ := by
              rw [hshift_eq, mul_add]
          _ ≤ Ccoord j / (T : ℝ) + (m : ℝ) * (Ccoord j / (T : ℝ)) :=
              add_le_add (hCcoord j T hT) ih
          _ = ((m + 1 : ℕ) : ℝ) * (Ccoord j / (T : ℝ)) := by push_cast; ring
    rcases Int.natAbs_eq n with h | h
    · rw [h]; exact hnat n.natAbs
    · have hsum_neg : ∑ x ∈ fGrid T k, ‖g (gridShiftCoord T j n x) - g x‖ =
          ∑ y ∈ fGrid T k, ‖g (gridShiftCoord T j (-n) y) - g y‖ := by
        refine Finset.sum_bij (fun x _ ↦ gridShiftCoord T j n x)
          (fun x hx ↦ gridShiftCoord_mem_fGrid hT j n hx)
          (fun x hx y hy h' ↦ (gridShiftCoord_bij hT j n).injOn hx hy h')
          (fun y hy ↦ let ⟨x, hx, hxy⟩ := (gridShiftCoord_bij hT j n).surjOn hy; ⟨x, hx, hxy⟩)
          (fun x hx ↦ ?_)
        have hinv : gridShiftCoord T j (-n) (gridShiftCoord T j n x) = x := by
          ext i; by_cases hi : i = j
          · subst hi; simp [gridShiftCoord, gridShiftStep_add,
              gridShiftStep_zero hT (Fintype.mem_piFinset.mp hx i)]
          · simp [gridShiftCoord, hi]
        rw [hinv, norm_sub_rev]
      rw [hsum_neg, show -n = (n.natAbs : ℤ) by linarith]
      exact hnat n.natAbs
  -- Telescope across coordinates `0, 1, ..., k - 1`.
  refine ⟨∑ j : Fin k, (a j).natAbs * Ccoord j,
    sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hCcoord_nn j), fun T hT ↦ ?_⟩
  let partialShift (m : ℕ) (x : Fin k → ℝ) : Fin k → ℝ :=
    fun j ↦ if j.1 < m then gridShiftStep T (a j) (x j) else x j
  have hpart_mem (m : ℕ) {x : Fin k → ℝ} (hx : x ∈ fGrid T k) : partialShift m x ∈ fGrid T k :=
    Fintype.mem_piFinset.mpr fun j ↦ by
      dsimp only [partialShift]; split_ifs
      · exact gridShiftStep_mem_angularFourierGrid hT (a j) (Fintype.mem_piFinset.mp hx j)
      · exact Fintype.mem_piFinset.mp hx j
  have hpart_bij (m : ℕ) : Set.BijOn (partialShift m) (fGrid T k : Set (Fin k → ℝ))
      (fGrid T k : Set (Fin k → ℝ)) := by
    let inv (y : Fin k → ℝ) : Fin k → ℝ :=
      fun j ↦ if j.1 < m then gridShiftStep T (-(a j)) (y j) else y j
    refine ⟨fun x hx ↦ hpart_mem m hx, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ⟨inv y, ?_, ?_⟩⟩
    · ext j; have hj := congrFun hxy j; dsimp only [partialShift] at hj
      split_ifs at hj
      · have h1 := congrArg (gridShiftStep T (-(a j))) hj
        rwa [gridShiftStep_add, gridShiftStep_add, add_neg_cancel,
          gridShiftStep_zero hT (Fintype.mem_piFinset.mp hx j),
          gridShiftStep_zero hT (Fintype.mem_piFinset.mp hy j)] at h1
      · exact hj
    · exact Fintype.mem_piFinset.mpr fun j ↦ by
        dsimp only [inv]; split_ifs
        · exact gridShiftStep_mem_angularFourierGrid hT (-(a j)) (Fintype.mem_piFinset.mp hy j)
        · exact Fintype.mem_piFinset.mp hy j
    · ext j; dsimp only [partialShift, inv]; split_ifs
      · rw [gridShiftStep_add, neg_add_cancel,
          gridShiftStep_zero hT (Fintype.mem_piFinset.mp hy j)]
      · rfl
  have hind (m : ℕ) (hm : m ≤ k) :
      (2 * Real.pi / (T : ℝ)) ^ k * ∑ x ∈ fGrid T k, ‖g (partialShift m x) - g x‖ ≤
        (∑ j ∈ Finset.univ.filter fun j : Fin k ↦ j.1 < m, ((a j).natAbs : ℝ) * Ccoord j) /
          (T : ℝ) := by
    induction m with
    | zero =>
      simp [partialShift]
    | succ m ih =>
      let j₀ : Fin k := ⟨m, hm⟩
      have hstep (x : Fin k → ℝ) : partialShift (m + 1) x =
          gridShiftCoord T j₀ (a j₀) (partialShift m x) := by
        ext j; dsimp only [partialShift, gridShiftCoord]
        by_cases hj : j = j₀
        · subst hj; simp [j₀]
        · rw [Function.update_of_ne hj]
          have hiff : j.1 < m + 1 ↔ j.1 < m := by
            have : j.1 ≠ m := fun h ↦ hj (Fin.ext h)
            omega
          simp [hiff]
      have htri (x : Fin k → ℝ) :
          ‖g (partialShift (m + 1) x) - g x‖ ≤
            ‖g (gridShiftCoord T j₀ (a j₀) (partialShift m x)) - g (partialShift m x)‖ +
            ‖g (partialShift m x) - g x‖ := by
        rw [hstep x]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hshift_eq : ∑ x ∈ fGrid T k,
            ‖g (gridShiftCoord T j₀ (a j₀) (partialShift m x)) - g (partialShift m x)‖ =
          ∑ y ∈ fGrid T k, ‖g (gridShiftCoord T j₀ (a j₀) y) - g y‖ :=
        Finset.sum_bij (fun x _ ↦ partialShift m x) (fun x hx ↦ hpart_mem m hx)
          (fun x hx y hy h ↦ (hpart_bij m).injOn hx hy h)
          (fun y hy ↦ let ⟨x, hx, hxy⟩ := (hpart_bij m).surjOn hy; ⟨x, hx, hxy⟩)
          (fun _ _ ↦ rfl)
      have hfilt : (Finset.univ.filter fun j : Fin k ↦ j.1 < m + 1) =
          insert j₀ (Finset.univ.filter fun j : Fin k ↦ j.1 < m) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j₀]
        omega
      have hnotmem : j₀ ∉ Finset.univ.filter fun j : Fin k ↦ j.1 < m := by simp [j₀]
      calc (2 * Real.pi / (T : ℝ)) ^ k * ∑ x ∈ fGrid T k, ‖g (partialShift (m + 1) x) - g x‖
          ≤ (2 * Real.pi / (T : ℝ)) ^ k *
              ((∑ x ∈ fGrid T k, ‖g (gridShiftCoord T j₀ (a j₀) (partialShift m x)) -
                g (partialShift m x)‖) +
              ∑ x ∈ fGrid T k, ‖g (partialShift m x) - g x‖) := by
            rw [← sum_add_distrib]
            exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ htri x) (by positivity)
        _ = (2 * Real.pi / (T : ℝ)) ^ k *
              ∑ y ∈ fGrid T k, ‖g (gridShiftCoord T j₀ (a j₀) y) - g y‖ +
            (2 * Real.pi / (T : ℝ)) ^ k * ∑ x ∈ fGrid T k, ‖g (partialShift m x) - g x‖ := by
            rw [hshift_eq, mul_add]
        _ ≤ ((a j₀).natAbs : ℝ) * (Ccoord j₀ / (T : ℝ)) +
            (∑ j ∈ Finset.univ.filter fun j : Fin k ↦ j.1 < m,
              ((a j).natAbs : ℝ) * Ccoord j) / (T : ℝ) :=
            add_le_add (hsingle j₀ (a j₀) T hT) (ih (by omega))
        _ = (∑ j ∈ Finset.univ.filter fun j : Fin k ↦ j.1 < m + 1,
              ((a j).natAbs : ℝ) * Ccoord j) / (T : ℝ) := by
            rw [hfilt, sum_insert hnotmem, add_div, mul_div_assoc]
  have hk_eq : partialShift k = gridShiftVec T a := funext fun x ↦ funext fun j ↦ by
    simp [partialShift, gridShiftVec, j.2]
  have hfilt_univ : (Finset.univ.filter fun j : Fin k ↦ j.1 < k) = Finset.univ := by
    ext j; simp
  simpa only [hk_eq, hfilt_univ] using hind k le_rfl

end DiscretizationShiftBound

end Papers.arxiv_2410_15187
