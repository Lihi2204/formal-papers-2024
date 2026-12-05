module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seongmin Kim, "Inhomogeneous
   Khintchine–Groshev theorem without monotonicity", arXiv:2411.07932,
   https://arxiv.org/abs/2411.07932, DOI: https://doi.org/10.1112/blms.70114. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2411_07932.Preliminaries

/-!
# Quasi-Independence on Average for Rational Inhomogeneous Shifts

This module formalizes Section 4.1 of Seongmin Kim, *Inhomogeneous Khintchine–Groshev theorem
without monotonicity* (`KG.tex`), establishing quasi-independence
on average for rational inhomogeneous shifts `y = a / b ∈ ℚ^m` whenever `2 ≤ n * m`:

1. **Rational-shift coprime target sets (`A''_{n,m}(q, δ)`)**: specialization `rationalTargetSet`
   of `coprimeTargetSet` to a fixed rational shift `j ↦ (a j : ℝ) / (b : ℝ)`, with membership,
   measurability, and inclusion API.
2. **One-row pairwise overlap bound (`\label{rationalqia}`)**: for `n = 1`, `1 ≤ q`, `0 < b`,
   nonzero `r : ℤ` with `r.natAbs < q`, and `0 ≤ δ₁, δ₂`, an explicit overlap bound
   `(8 * b * δ₁ * δ₂)^m` via translation-folding onto `[0, 1)^m`, affine rescaling, fiber counting
   modulo `q / gcd(q, |r|)`, and Gallagher's overlap lemma
   (`DiophantineApproximation.tsum_volume_openCube_inter_add_int_le`).
3. **Quasi-independence on average for `2 ≤ n * m` (`\label{thm5}`)**: shell-measure divergence
   and `ProbabilityTheory.IsShellQuasiIndepOnAverage` for the rational-shift coprime target family
   over `Int.shellFinset (Fin n)`, combining non-parallel overlap bounds, one-row reduction on
   parallel pairs, the rational-shift overlap bound, and shell volume comparability.
4. **Non-vacuity witnesses**: positive and negative membership witnesses for `rationalTargetSet` on
   `Fin 1 × Fin 2 → ℝ` at the reduced rational shift `(1 / 2, 0)`.

## Main declarations

- `Papers.«arxiv-2411.07932».rationalTargetSet`,
  `Papers.«arxiv-2411.07932».rationalTargetSet_def`,
  `Papers.«arxiv-2411.07932».mem_rationalTargetSet`,
  `Papers.«arxiv-2411.07932».measurableSet_rationalTargetSet`,
  `Papers.«arxiv-2411.07932».rationalTargetSet_subset_unitCube`,
  `Papers.«arxiv-2411.07932».rationalTargetSet_subset_inhomLinearFormSet`
- `Papers.«arxiv-2411.07932».volume_rationalTargetSet_one_inter_inhomLinearFormSet_le`,
  `Papers.«arxiv-2411.07932».volume_real_rationalTargetSet_one_inter_inhomLinearFormSet_le`,
  `Papers.«arxiv-2411.07932».volume_real_rationalTargetSet_one_inter_le`
- `Papers.«arxiv-2411.07932».tendsto_shellMeasureSum_rationalTargetSet`,
  `Papers.«arxiv-2411.07932».isShellQuasiIndepOnAverage_rationalTargetSet`
- `Papers.«arxiv-2411.07932».mem_rationalTargetSet_fin_one_two`,
  `Papers.«arxiv-2411.07932».notMem_rationalTargetSet_fin_one_two`

## Source correspondence

Corresponds to lines 93–96 and Section 4.1 of `KG.tex`:
- Rational-shift target sets `A''_{n,m}(q, δ)` (lines 93–96, Section 4.1):
  `rationalTargetSet`, `rationalTargetSet_def`, `mem_rationalTargetSet`,
  `measurableSet_rationalTargetSet`, `rationalTargetSet_subset_unitCube`,
  `rationalTargetSet_subset_inhomLinearFormSet`.
- `\label{rationalqia}`: `volume_rationalTargetSet_one_inter_inhomLinearFormSet_le`,
  `volume_real_rationalTargetSet_one_inter_inhomLinearFormSet_le`,
  `volume_real_rationalTargetSet_one_inter_le`.
- `\label{thm5}`: `tendsto_shellMeasureSum_rationalTargetSet`,
  `isShellQuasiIndepOnAverage_rationalTargetSet`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Measure Set
open scoped ENNReal

namespace Papers.arxiv_2411_07932

open DiophantineApproximation

/-! ### Section 1: Rational-Shift Coprime Target Sets -/

section Defs

/-- The rational-shift coprime target set inside `[0, 1)^{n × m}`, specializing
`coprimeTargetSet` to the fixed rational shift `j ↦ (a j : ℝ) / (b : ℝ)`. -/
noncomputable def rationalTargetSet (n m : ℕ) (a : Fin m → ℤ) (b : ℕ) (q : Fin n → ℤ) (δ : ℝ) :
    Set (Fin n × Fin m → ℝ) :=
  coprimeTargetSet n m a b (fun j ↦ (a j : ℝ) / (b : ℝ)) q δ

lemma rationalTargetSet_def (n m : ℕ) (a : Fin m → ℤ) (b : ℕ) (q : Fin n → ℤ) (δ : ℝ) :
    rationalTargetSet n m a b q δ =
      coprimeTargetSet n m a b (fun j ↦ (a j : ℝ) / (b : ℝ)) q δ := rfl

@[simp, grind =] lemma mem_rationalTargetSet {n m : ℕ} {a : Fin m → ℤ} {b : ℕ} {q : Fin n → ℤ}
    {δ : ℝ} {x : Fin n × Fin m → ℝ} :
    x ∈ rationalTargetSet n m a b q δ ↔
      x ∈ unitCube (Fin n × Fin m) ∧
        ∃ p : Fin m → ℤ,
          (∀ j : Fin m, |realLinearForm q x j - (p j : ℝ) - (a j : ℝ) / (b : ℝ)| < δ) ∧
          coprimeCoordCond q a b p := by
  rw [rationalTargetSet_def, mem_coprimeTargetSet]

/-- Every rational-shift coprime target set is measurable. -/
theorem measurableSet_rationalTargetSet (n m : ℕ) (a : Fin m → ℤ) (b : ℕ) (q : Fin n → ℤ)
    (δ : ℝ) : MeasurableSet (rationalTargetSet n m a b q δ) :=
  measurableSet_coprimeTargetSet n m a b (fun j ↦ (a j : ℝ) / (b : ℝ)) q δ

/-- Every rational-shift coprime target set is contained in
`DiophantineApproximation.unitCube (Fin n × Fin m)`. -/
theorem rationalTargetSet_subset_unitCube (n m : ℕ) (a : Fin m → ℤ) (b : ℕ) (q : Fin n → ℤ)
    (δ : ℝ) : rationalTargetSet n m a b q δ ⊆ unitCube (Fin n × Fin m) :=
  coprimeTargetSet_subset_unitCube n m a b (fun j ↦ (a j : ℝ) / (b : ℝ)) q δ

/-- Every rational-shift coprime target set is contained in the corresponding
`DiophantineApproximation.inhomLinearFormSet`. -/
theorem rationalTargetSet_subset_inhomLinearFormSet (n m : ℕ) (a : Fin m → ℤ) (b : ℕ)
    (q : Fin n → ℤ) (δ : ℝ) :
    rationalTargetSet n m a b q δ ⊆
      inhomLinearFormSet n m (fun j ↦ (a j : ℝ) / (b : ℝ)) q δ :=
  coprimeTargetSet_subset_inhomLinearFormSet n m a b (fun j ↦ (a j : ℝ) / (b : ℝ)) q δ

end Defs

/-! ### Section 2: One-Row Pairwise Overlap Bound -/

section RationalOverlap

private lemma int_dvd_sub_natCast_imp_mod_eq {d u v : ℕ} (hd : 0 < d)
    (h : (d : ℤ) ∣ (u : ℤ) - (v : ℤ)) : u % d = v % d := by
  have : NeZero d := ⟨hd.ne'⟩
  have hz : (v : ZMod d) = (u : ZMod d) := by
    simpa only [Int.cast_natCast] using
      (ZMod.intCast_eq_intCast_iff_dvd_sub (v : ℤ) (u : ℤ) d).mpr h
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  exact hv.symm

private lemma affine_shift_ne_zero {m q b g : ℕ} (hq : 1 ≤ q) {r : ℤ} (hr0 : r ≠ 0)
    (hrq : r.natAbs < q) (hg : g = Nat.gcd q r.natAbs) (a : Fin m → ℤ) (p₀ : Fin m → Fin q)
    (hcop : Nat.gcd q (Int.vecGcd fun j ↦ (b : ℤ) * (p₀ j : ℤ) + a j) = 1) (s : Fin m → ℤ) :
    (fun j : Fin m ↦
      ((q / g : ℕ) : ℤ) * ((b : ℤ) * s j + a j) -
        (r / (g : ℤ)) * ((b : ℤ) * (p₀ j : ℤ) + a j)) ≠ 0 := by
  have hg_pos : 0 < g := hg ▸ Nat.gcd_pos_of_pos_left r.natAbs hq
  have hgq : g ∣ q := hg ▸ Nat.gcd_dvd_left q r.natAbs
  have hgr_nat : g ∣ r.natAbs := hg ▸ Nat.gcd_dvd_right q r.natAbs
  have hgr : (g : ℤ) ∣ r := Int.natCast_dvd.mpr hgr_nat
  have hr'_natAbs : (r / (g : ℤ)).natAbs = r.natAbs / g := by
    have hmul : g * (r / (g : ℤ)).natAbs = r.natAbs := by
      have := congrArg Int.natAbs (Int.mul_ediv_cancel' hgr)
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
    exact Nat.eq_of_mul_eq_mul_left hg_pos (hmul.trans (Nat.mul_div_cancel' hgr_nat).symm)
  have hcop_qr' : Nat.Coprime (q / g) (r / (g : ℤ)).natAbs := by
    rw [hr'_natAbs, hg]; exact Nat.coprime_div_gcd_div_gcd (hg ▸ hg_pos)
  intro hzero
  have hdvd_vec : q / g ∣ Int.vecGcd fun j ↦ (b : ℤ) * (p₀ j : ℤ) + a j :=
    Int.dvd_vecGcd_iff.mpr fun j ↦ by
      have hj := congrFun hzero j
      dsimp only [Pi.zero_apply] at hj
      have hdvd_mul : ((q / g : ℕ) : ℤ) ∣ (r / (g : ℤ)) * ((b : ℤ) * (p₀ j : ℤ) + a j) :=
        ⟨(b : ℤ) * s j + a j, by linarith⟩
      have hiscop : IsCoprime ((q / g : ℕ) : ℤ) (r / (g : ℤ)) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by
          simpa only [Int.gcd, Int.natAbs_natCast] using hcop_qr')
      exact Int.natCast_dvd.mp (hiscop.dvd_of_dvd_mul_left hdvd_mul)
  have hdvd_one : q / g ∣ 1 := hcop ▸ Nat.dvd_gcd (Nat.div_dvd_of_dvd hgq) hdvd_vec
  have hq'_eq : q / g = 1 := Nat.dvd_one.mp hdvd_one
  have hq_eq : q = g := by
    have := Nat.mul_div_cancel' hgq; rw [hq'_eq, mul_one] at this; exact this.symm
  have hle : g ≤ r.natAbs := hg ▸ Nat.gcd_le_right q (Int.natAbs_pos.mpr hr0)
  omega

private lemma card_fiber_affine_shift_le {m q b g : ℕ} (hq : 1 ≤ q) (hb : 0 < b) {r : ℤ}
    (hg : g = Nat.gcd q r.natAbs) (a : Fin m → ℤ) (S : Finset (Fin m → Fin q))
    (k : Fin m → ℤ) [DecidablePred fun p₀ : Fin m → Fin q ↦
      ∃ s : Fin m → ℤ, (fun j : Fin m ↦
        ((q / g : ℕ) : ℤ) * ((b : ℤ) * s j + a j) -
          (r / (g : ℤ)) * ((b : ℤ) * (p₀ j : ℤ) + a j)) = k] :
    (S.filter fun p₀ : Fin m → Fin q ↦
      ∃ s : Fin m → ℤ, (fun j : Fin m ↦
        ((q / g : ℕ) : ℤ) * ((b : ℤ) * s j + a j) -
          (r / (g : ℤ)) * ((b : ℤ) * (p₀ j : ℤ) + a j)) = k).card ≤ g ^ m := by
  have hg_pos : 0 < g := hg ▸ Nat.gcd_pos_of_pos_left r.natAbs hq
  have hgq : g ∣ q := hg ▸ Nat.gcd_dvd_left q r.natAbs
  have hgr_nat : g ∣ r.natAbs := hg ▸ Nat.gcd_dvd_right q r.natAbs
  have hgr : (g : ℤ) ∣ r := Int.natCast_dvd.mpr hgr_nat
  have hq'_pos : 0 < q / g := Nat.div_pos (Nat.le_of_dvd hq hgq) hg_pos
  have hq_eq : q = g * (q / g) := (Nat.mul_div_cancel' hgq).symm
  have hr'_natAbs : (r / (g : ℤ)).natAbs = r.natAbs / g := by
    have hmul : g * (r / (g : ℤ)).natAbs = r.natAbs := by
      have := congrArg Int.natAbs (Int.mul_ediv_cancel' hgr)
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
    exact Nat.eq_of_mul_eq_mul_left hg_pos (hmul.trans (Nat.mul_div_cancel' hgr_nat).symm)
  have hiscop : IsCoprime ((q / g : ℕ) : ℤ) (r / (g : ℤ)) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by
      rw [Int.gcd, Int.natAbs_natCast, hr'_natAbs, hg]
      exact Nat.coprime_div_gcd_div_gcd (hg ▸ hg_pos))
  set F : Finset (Fin m → Fin q) := S.filter fun p₀ : Fin m → Fin q ↦
    ∃ s : Fin m → ℤ, (fun j : Fin m ↦
      ((q / g : ℕ) : ℤ) * ((b : ℤ) * s j + a j) -
        (r / (g : ℤ)) * ((b : ℤ) * (p₀ j : ℤ) + a j)) = k
  rcases F.eq_empty_or_nonempty with hF | ⟨p₁, hp₁⟩
  · rw [hF]; simp
  · obtain ⟨s₁, hs₁⟩ := (Finset.mem_filter.mp hp₁).2
    have hmod : ∀ p₀ ∈ F, ∀ j : Fin m, (p₀ j : ℕ) % (q / g) = (p₁ j : ℕ) % (q / g) :=
      fun p₀ hp₀ j ↦ by
        obtain ⟨s₀, hs₀⟩ := (Finset.mem_filter.mp hp₀).2
        have hj0 := congrFun hs₀ j
        have hj1 := congrFun hs₁ j
        have hmul_b : (b : ℤ) * (((q / g : ℕ) : ℤ) * (s₀ j - s₁ j)) =
            (b : ℤ) * ((r / (g : ℤ)) * ((p₀ j : ℤ) - (p₁ j : ℤ))) := by linarith
        have hcancel : ((q / g : ℕ) : ℤ) * (s₀ j - s₁ j) =
            (r / (g : ℤ)) * ((p₀ j : ℤ) - (p₁ j : ℤ)) :=
          mul_left_cancel₀ (Nat.cast_ne_zero.mpr hb.ne') hmul_b
        have hdvd : ((q / g : ℕ) : ℤ) ∣ (p₀ j : ℤ) - (p₁ j : ℤ) :=
          hiscop.dvd_of_dvd_mul_left ⟨s₀ j - s₁ j, hcancel.symm⟩
        exact int_dvd_sub_natCast_imp_mod_eq hq'_pos hdvd
    let f : (Fin m → Fin q) → (Fin m → Fin g) := fun p₀ j ↦
      ⟨(p₀ j : ℕ) / (q / g), (Nat.div_lt_iff_lt_mul hq'_pos).mpr (hq_eq ▸ (p₀ j).isLt)⟩
    have hf_inj : Set.InjOn f (F : Set (Fin m → Fin q)) := fun p₀ hp₀ p₀' hp₀' heq ↦ by
      funext j
      have hdiv : (p₀ j : ℕ) / (q / g) = (p₀' j : ℕ) / (q / g) :=
        congrArg Fin.val (congrFun heq j)
      have h1 := Nat.div_add_mod (p₀ j : ℕ) (q / g)
      have h2 := Nat.div_add_mod (p₀' j : ℕ) (q / g)
      rw [hdiv, hmod p₀ hp₀ j, ← hmod p₀' hp₀' j] at h1
      exact Fin.ext (by omega)
    have hle := Finset.card_le_card_of_injOn f (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      hf_inj
    simpa only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const] using hle

private lemma sum_tsum_affine_shift_le {m q b g : ℕ} (hq : 1 ≤ q) (hb : 0 < b) {r : ℤ}
    (hr0 : r ≠ 0) (hrq : r.natAbs < q) (hg : g = Nat.gcd q r.natAbs) (a : Fin m → ℤ)
    (φ : (Fin m → ℤ) → ℝ≥0∞) :
    let S : Finset (Fin m → Fin q) := Finset.univ.filter fun p₀ ↦
      Nat.gcd q (Int.vecGcd fun j ↦ (b : ℤ) * (p₀ j : ℤ) + a j) = 1
    let J : (Fin m → Fin q) → (Fin m → ℤ) → (Fin m → ℤ) := fun p₀ s j ↦
      ((q / g : ℕ) : ℤ) * ((b : ℤ) * s j + a j) -
        (r / (g : ℤ)) * ((b : ℤ) * (p₀ j : ℤ) + a j)
    ∑ p₀ ∈ S, ∑' s : Fin m → ℤ, φ (J p₀ s) ≤
      ((g ^ m : ℕ) : ℝ≥0∞) * ∑' k : {k : Fin m → ℤ // k ≠ 0}, φ k.1 := by
  classical
  intro S J
  have hg_pos : 0 < g := hg ▸ Nat.gcd_pos_of_pos_left r.natAbs hq
  have hgq : g ∣ q := hg ▸ Nat.gcd_dvd_left q r.natAbs
  have hq'_pos : 0 < q / g := Nat.div_pos (Nat.le_of_dvd hq hgq) hg_pos
  have hJ_ne : ∀ p₀ ∈ S, ∀ s : Fin m → ℤ, J p₀ s ≠ 0 := fun p₀ hp₀ s ↦
    affine_shift_ne_zero hq hr0 hrq hg a p₀ (Finset.mem_filter.mp hp₀).2 s
  have hJ_inj (p₀ : Fin m → Fin q) : Function.Injective (J p₀) := fun s₁ s₂ heq ↦ by
    funext j
    have hj := congrFun heq j
    dsimp only [J] at hj
    have hmul : (((q / g : ℕ) : ℤ) * (b : ℤ)) * (s₁ j - s₂ j) = 0 := by linarith
    have hqb_ne : ((q / g : ℕ) : ℤ) * (b : ℤ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hq'_pos.ne') (Nat.cast_ne_zero.mpr hb.ne')
    have hsub : s₁ j - s₂ j = 0 := (mul_eq_zero.mp hmul).resolve_left hqb_ne
    linarith
  have hfiber (k : {k : Fin m → ℤ // k ≠ 0}) :
      ∑ p₀ ∈ S, ∑' s : Fin m → ℤ, (if J p₀ s = k.1 then φ k.1 else 0) ≤
        ((g ^ m : ℕ) : ℝ≥0∞) * φ k.1 := by
    let F : Finset (Fin m → Fin q) := S.filter fun p₀ ↦ ∃ s : Fin m → ℤ, J p₀ s = k.1
    have hinner : ∀ p₀ ∈ S,
        ∑' s : Fin m → ℤ, (if J p₀ s = k.1 then φ k.1 else 0) =
          if p₀ ∈ F then φ k.1 else 0 := fun p₀ hp₀S ↦ by
      by_cases hp₀ : p₀ ∈ F
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp₀ h)]
        obtain ⟨s₀, hs₀⟩ := (Finset.mem_filter.mp hp₀).2
        rw [tsum_eq_single s₀]
        · exact ite_eq_left_iff.mpr (fun h ↦ absurd hs₀ h)
        · intro s hs
          exact ite_eq_right_iff.mpr fun hsk ↦ False.elim (hs (hJ_inj p₀ (hsk.trans hs₀.symm)))
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp₀)]
        exact tsum_eq_zero_iff.mpr fun s ↦
          ite_eq_right_iff.mpr fun hsk ↦ False.elim (hp₀ (Finset.mem_filter.mpr ⟨hp₀S, s, hsk⟩))
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_left (Nat.cast_le.mpr (card_fiber_affine_shift_le hq hb hg a S k.1)) (φ k.1)
  have hdecomp : ∀ p₀ ∈ S, ∀ s : Fin m → ℤ,
      φ (J p₀ s) = ∑' k : {k : Fin m → ℤ // k ≠ 0}, if J p₀ s = k.1 then φ k.1 else 0 :=
    fun p₀ hp₀ s ↦ by
      rw [tsum_eq_single (⟨J p₀ s, hJ_ne p₀ hp₀ s⟩ : {k : Fin m → ℤ // k ≠ 0})]
      · simp
      · intro k hk
        exact ite_eq_right_iff.mpr fun h ↦
          False.elim (hk (Subtype.ext h.symm))
  calc ∑ p₀ ∈ S, ∑' s : Fin m → ℤ, φ (J p₀ s)
      = ∑ p₀ ∈ S, ∑' s : Fin m → ℤ, ∑' k : {k : Fin m → ℤ // k ≠ 0},
          if J p₀ s = k.1 then φ k.1 else 0 :=
        Finset.sum_congr rfl fun p₀ hp₀ ↦ tsum_congr fun s ↦ hdecomp p₀ hp₀ s
    _ = ∑ p₀ ∈ S, ∑' k : {k : Fin m → ℤ // k ≠ 0}, ∑' s : Fin m → ℤ,
          if J p₀ s = k.1 then φ k.1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ tsum_comm
    _ = ∑' k : {k : Fin m → ℤ // k ≠ 0}, ∑ p₀ ∈ S, ∑' s : Fin m → ℤ,
          if J p₀ s = k.1 then φ k.1 else 0 :=
        (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
    _ ≤ ∑' k : {k : Fin m → ℤ // k ≠ 0}, ((g ^ m : ℕ) : ℝ≥0∞) * φ k.1 := tsum_le_tsum hfiber
    _ = ((g ^ m : ℕ) : ℝ≥0∞) * ∑' k : {k : Fin m → ℤ // k ≠ 0}, φ k.1 := ENNReal.tsum_mul_left

private lemma volume_box_inter_eq_scaled_openCube {m q b g : ℕ} (hq : 1 ≤ q) (hb : 0 < b)
    {r : ℤ} (hr0 : r ≠ 0) (hg : g = Nat.gcd q r.natAbs) (a : Fin m → ℤ)
    (p₀ : Fin m → Fin q) (s : Fin m → ℤ) (δ₁ δ₂ : ℝ) :
    let y : Fin m → ℝ := fun j ↦ (a j : ℝ) / (b : ℝ)
    let lam : ℝ := ((b : ℝ) * (q : ℝ) * (r : ℝ)) / (g : ℝ)
    let R₁ : ℝ := (b : ℝ) * (r.natAbs : ℝ) * δ₁ / (g : ℝ)
    let R₂ : ℝ := (b : ℝ) * (q : ℝ) * δ₂ / (g : ℝ)
    let J : Fin m → ℤ := fun j ↦
      ((q / g : ℕ) : ℤ) * ((b : ℤ) * s j + a j) -
        (r / (g : ℤ)) * ((b : ℤ) * (p₀ j : ℤ) + a j)
    (volume : Measure (Fin m → ℝ))
        ({u : Fin m → ℝ | ∀ j, |(q : ℝ) * u j - ((p₀ j : ℕ) : ℝ) - y j| < δ₁} ∩
         {u : Fin m → ℝ | ∀ j, |(r : ℝ) * u j - (s j : ℝ) - y j| < δ₂}) =
      ENNReal.ofReal ((|lam|⁻¹) ^ m) *
        (volume : Measure (Fin m → ℝ))
          (openCube m R₁ ∩
            ((fun w : Fin m → ℝ ↦ w + fun j ↦ (J j : ℝ)) '' openCube m R₂)) := by
  intro y lam R₁ R₂ J
  have hg_pos : 0 < g := hg ▸ Nat.gcd_pos_of_pos_left r.natAbs hq
  have hgq : g ∣ q := hg ▸ Nat.gcd_dvd_left q r.natAbs
  have hgr_nat : g ∣ r.natAbs := hg ▸ Nat.gcd_dvd_right q r.natAbs
  have hgr : (g : ℤ) ∣ r := Int.natCast_dvd.mpr hgr_nat
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hb_pos_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hg_pos_r : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
  have hr_ne_r : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr0
  have hr_abs_pos : (0 : ℝ) < (r.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hr0)
  have hlam_ne : lam ≠ 0 := by
    dsimp only [lam]; positivity [hq_pos_r, hb_pos_r, hg_pos_r, hr_ne_r]
  have hq'_cast : ((q / g : ℕ) : ℝ) = (q : ℝ) / (g : ℝ) :=
    Nat.cast_div hgq hg_pos_r.ne'
  have hr'_cast : ((r / (g : ℤ) : ℤ) : ℝ) = (r : ℝ) / (g : ℝ) := by
    have hmul : (g : ℝ) * ((r / (g : ℤ) : ℤ) : ℝ) = (r : ℝ) := by
      exact_mod_cast Int.mul_ediv_cancel' hgr
    exact eq_div_of_mul_eq hg_pos_r.ne' (by linarith)
  have hr'_abs : |((r / (g : ℤ) : ℤ) : ℝ)| = (r.natAbs : ℝ) / (g : ℝ) := by
    rw [hr'_cast, abs_div, abs_of_pos hg_pos_r, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast]
  have hLHS_pi :
      {u : Fin m → ℝ | ∀ j, |(q : ℝ) * u j - ((p₀ j : ℕ) : ℝ) - y j| < δ₁} ∩
      {u : Fin m → ℝ | ∀ j, |(r : ℝ) * u j - (s j : ℝ) - y j| < δ₂} =
      Set.univ.pi fun j : Fin m ↦
        {t : ℝ | |(q : ℝ) * t - ((p₀ j : ℕ) : ℝ) - y j| < δ₁} ∩
        {t : ℝ | |(r : ℝ) * t - (s j : ℝ) - y j| < δ₂} := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ_pi]
    exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨h1 j, h2 j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩
  have hRHS_pi :
      openCube m R₁ ∩
        ((fun w : Fin m → ℝ ↦ w + fun j ↦ (J j : ℝ)) '' openCube m R₂) =
      Set.univ.pi fun j : Fin m ↦
        Set.Ioo (-R₁) R₁ ∩ Set.Ioo ((J j : ℝ) - R₂) ((J j : ℝ) + R₂) := by
    ext v
    simp only [Set.mem_inter_iff, mem_openCube, Set.mem_image, Set.mem_univ_pi, Set.mem_Ioo]
    refine ⟨fun ⟨hv, w, hw, hwv⟩ j ↦ ?_, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ v j - (J j : ℝ),
      fun j ↦ ⟨by linarith [(h j).2.1], by linarith [(h j).2.2]⟩, funext fun j ↦ by simp⟩⟩
    have hvj : w j + (J j : ℝ) = v j := congrFun hwv j
    exact ⟨hv j, ⟨by linarith [(hw j).1], by linarith [(hw j).2]⟩⟩
  have hcoord (j : Fin m) :
      (volume : Measure ℝ)
          ({t : ℝ | |(q : ℝ) * t - ((p₀ j : ℕ) : ℝ) - y j| < δ₁} ∩
           {t : ℝ | |(r : ℝ) * t - (s j : ℝ) - y j| < δ₂}) =
        ENNReal.ofReal |lam|⁻¹ *
          (volume : Measure ℝ) (Set.Ioo (-R₁) R₁ ∩ Set.Ioo ((J j : ℝ) - R₂) ((J j : ℝ) + R₂)) := by
    let c : ℝ := ((r / (g : ℤ) : ℤ) : ℝ) * ((b : ℝ) * ((p₀ j : ℕ) : ℝ) + (a j : ℝ))
    let T : Set ℝ := Set.Ioo (-R₁) R₁ ∩ Set.Ioo ((J j : ℝ) - R₂) ((J j : ℝ) + R₂)
    have hpre : (lam * ·) ⁻¹' ((· + (-c)) ⁻¹' T) =
        {t : ℝ | |(q : ℝ) * t - ((p₀ j : ℕ) : ℝ) - y j| < δ₁} ∩
        {t : ℝ | |(r : ℝ) * t - (s j : ℝ) - y j| < δ₂} := by
      ext t
      have h1 : lam * t + (-c) =
          ((b : ℝ) * ((r / (g : ℤ) : ℤ) : ℝ)) * ((q : ℝ) * t - ((p₀ j : ℕ) : ℝ) - y j) := by
        dsimp only [lam, c, y]; rw [hr'_cast]; field_simp [hb_pos_r.ne', hg_pos_r.ne']; ring
      have h2 : lam * t + (-c) - (J j : ℝ) =
          ((b : ℝ) * ((q / g : ℕ) : ℝ)) * ((r : ℝ) * t - (s j : ℝ) - y j) := by
        dsimp only [lam, c, J, y]
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, hq'_cast, hr'_cast]
        field_simp [hb_pos_r.ne', hg_pos_r.ne']; ring
      have hbr'_pos : (0 : ℝ) < |(b : ℝ) * ((r / (g : ℤ) : ℤ) : ℝ)| := by
        rw [abs_mul, abs_of_pos hb_pos_r, hr'_abs]; positivity
      have hbq'_pos : (0 : ℝ) < |(b : ℝ) * ((q / g : ℕ) : ℝ)| := by
        rw [abs_mul, abs_of_pos hb_pos_r, hq'_cast, abs_of_pos (by positivity)]; positivity
      have hR₁_eq : R₁ = |(b : ℝ) * ((r / (g : ℤ) : ℤ) : ℝ)| * δ₁ := by
        rw [abs_mul, abs_of_pos hb_pos_r, hr'_abs]; dsimp only [R₁]; ring
      have hR₂_eq : R₂ = |(b : ℝ) * ((q / g : ℕ) : ℝ)| * δ₂ := by
        rw [abs_mul, abs_of_pos hb_pos_r, hq'_cast, abs_of_pos (by positivity)]
        dsimp only [R₂]; ring
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq, T]
      rw [show (-R₁ < lam * t + -c ∧ lam * t + -c < R₁) ↔ |lam * t + -c| < R₁ from abs_lt.symm,
        show ((J j : ℝ) - R₂ < lam * t + -c ∧ lam * t + -c < (J j : ℝ) + R₂) ↔
          |lam * t + -c - (J j : ℝ)| < R₂ from by
            rw [abs_lt]; constructor <;> intro ⟨hl, hr⟩ <;> constructor <;> linarith,
        h2, h1, hR₁_eq, hR₂_eq,
        abs_mul ((b : ℝ) * ((r / (g : ℤ) : ℤ) : ℝ)), abs_mul ((b : ℝ) * ((q / g : ℕ) : ℝ)),
        mul_lt_mul_iff_right₀ hbr'_pos, mul_lt_mul_iff_right₀ hbq'_pos]
    rw [← hpre, Real.volume_preimage_mul_left hlam_ne, measure_preimage_add_right volume (-c) T,
      abs_inv]
  rw [hLHS_pi, hRHS_pi, MeasureTheory.volume_pi_pi, MeasureTheory.volume_pi_pi]
  simp_rw [hcoord]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ |lam|⁻¹)]

private lemma measurableSet_rationalShift_box {m : ℕ} (c : ℤ) (y : Fin m → ℝ) (p : Fin m → ℝ)
    (δ : ℝ) :
    MeasurableSet {u : Fin m → ℝ | ∀ j, |(c : ℝ) * u j - p j - y j| < δ} := by
  have hset : {u : Fin m → ℝ | ∀ j, |(c : ℝ) * u j - p j - y j| < δ} =
      ⋂ j : Fin m, {u : Fin m → ℝ | |(c : ℝ) * u j - p j - y j| < δ} := by
    ext u; simp
  rw [hset]
  exact MeasurableSet.iInter fun j ↦ measurableSet_lt
    (continuous_abs.measurable.comp
      (((measurable_const.mul (measurable_pi_apply j)).sub measurable_const).sub measurable_const))
    measurable_const

private lemma preimage_add_neg_union_rationalShift_boxes {m : ℕ} (r : ℤ) (y : Fin m → ℝ)
    (δ₂ : ℝ) (k : Fin m → ℤ) :
    (fun u : Fin m → ℝ ↦ u + fun j ↦ -(k j : ℝ)) ⁻¹'
        {u : Fin m → ℝ | ∃ s : Fin m → ℤ, ∀ j, |(r : ℝ) * u j - (s j : ℝ) - y j| < δ₂} =
      {u : Fin m → ℝ | ∃ s : Fin m → ℤ, ∀ j, |(r : ℝ) * u j - (s j : ℝ) - y j| < δ₂} := by
  ext u
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pi.add_apply]
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨fun j ↦ s j + r * k j, fun j ↦ ?_⟩,
    fun ⟨s, hs⟩ ↦ ⟨fun j ↦ s j - r * k j, fun j ↦ ?_⟩⟩
  · have hval : (r : ℝ) * u j - ((s j + r * k j : ℤ) : ℝ) - y j =
        (r : ℝ) * (u j + -(k j : ℝ)) - (s j : ℝ) - y j := by push_cast; ring
    rw [hval]; exact hs j
  · have hval : (r : ℝ) * (u j + -(k j : ℝ)) - ((s j - r * k j : ℤ) : ℝ) - y j =
        (r : ℝ) * u j - (s j : ℝ) - y j := by push_cast; ring
    rw [hval]; exact hs j

private lemma volume_iUnion_unitCube_inter_boxes_le {m q : ℕ} (r : ℤ) (y : Fin m → ℝ)
    (δ₁ δ₂ : ℝ) (p₀ : Fin m → Fin q) :
    let B₁ : Set (Fin m → ℝ) := {u | ∀ j, |(q : ℝ) * u j - ((p₀ j : ℕ) : ℝ) - y j| < δ₁}
    let U₂ : Set (Fin m → ℝ) := {u | ∃ s : Fin m → ℤ, ∀ j, |(r : ℝ) * u j - (s j : ℝ) - y j| < δ₂}
    volume (⋃ k : Fin m → ℤ,
      (unitCube (Fin m) ∩
        ((fun u : Fin m → ℝ ↦ u + fun j ↦ -(k j : ℝ)) ⁻¹' B₁)) ∩ U₂) ≤
      ∑' s : Fin m → ℤ,
        (volume : Measure (Fin m → ℝ))
          (B₁ ∩ {u : Fin m → ℝ | ∀ j, |(r : ℝ) * u j - (s j : ℝ) - y j| < δ₂}) := by
  intro B₁ U₂
  let B₂ (s : Fin m → ℤ) : Set (Fin m → ℝ) :=
    {u | ∀ j, |(r : ℝ) * u j - (s j : ℝ) - y j| < δ₂}
  have hB₁_meas : MeasurableSet B₁ :=
    measurableSet_rationalShift_box (q : ℤ) y (fun j ↦ ((p₀ j : ℕ) : ℝ)) δ₁
  have hU₂_meas : MeasurableSet U₂ := by
    have hset : U₂ = ⋃ s : Fin m → ℤ, B₂ s := by ext u; simp [U₂, B₂]
    rw [hset]
    exact MeasurableSet.iUnion fun s ↦ measurableSet_rationalShift_box r y (fun j ↦ (s j : ℝ)) δ₂
  have hshift_vol (k : Fin m → ℤ) :
      volume ((unitCube (Fin m) ∩
          ((fun u : Fin m → ℝ ↦ u + fun j ↦ -(k j : ℝ)) ⁻¹' B₁)) ∩ U₂) =
        volume (((fun v : Fin m → ℝ ↦ v + fun j ↦ (k j : ℝ)) ⁻¹' unitCube (Fin m)) ∩
          (B₁ ∩ U₂)) := by
    have hpre_shift :
        (unitCube (Fin m) ∩
            ((fun u : Fin m → ℝ ↦ u + fun j ↦ -(k j : ℝ)) ⁻¹' B₁)) ∩ U₂ =
        (fun u : Fin m → ℝ ↦ u + fun j ↦ -(k j : ℝ)) ⁻¹'
          (((fun v : Fin m → ℝ ↦ v + fun j ↦ (k j : ℝ)) ⁻¹' unitCube (Fin m)) ∩
            (B₁ ∩ U₂)) := by
      ext u
      have hc : (u + fun j ↦ -(k j : ℝ)) + (fun j ↦ (k j : ℝ)) = u := funext fun j ↦ by simp
      have hu2 : (u + fun j ↦ -(k j : ℝ)) ∈ U₂ ↔ u ∈ U₂ := by
        simpa only [Set.mem_preimage] using
          Set.ext_iff.mp (preimage_add_neg_union_rationalShift_boxes r y δ₂ k) u
      simp only [Set.mem_inter_iff, Set.mem_preimage, hc, hu2]
      tauto
    rw [hpre_shift, measure_preimage_add_right volume (fun j ↦ -(k j : ℝ))]
  have hdisj : Pairwise (Disjoint on fun k : Fin m → ℤ ↦
      ((fun v : Fin m → ℝ ↦ v + fun j ↦ (k j : ℝ)) ⁻¹' unitCube (Fin m)) ∩
        (B₁ ∩ U₂)) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro v hv₁ hv₂
    apply hne; funext j
    have h1 := (mem_unitCube.mp hv₁.1) j
    have h2 := (mem_unitCube.mp hv₂.1) j
    simp only [Pi.add_apply] at h1 h2
    have hlt1 : (k₁ j : ℝ) - (k₂ j : ℝ) < 1 := by linarith
    have hlt2 : (k₂ j : ℝ) - (k₁ j : ℝ) < 1 := by linarith
    have hz1 : k₁ j - k₂ j < 1 := by exact_mod_cast hlt1
    have hz2 : k₂ j - k₁ j < 1 := by exact_mod_cast hlt2
    omega
  have hmeas' (k : Fin m → ℤ) : MeasurableSet
      (((fun v : Fin m → ℝ ↦ v + fun j ↦ (k j : ℝ)) ⁻¹' unitCube (Fin m)) ∩
        (B₁ ∩ U₂)) :=
    (measurableSet_unitCube.preimage (measurable_id.add measurable_const)).inter
      (hB₁_meas.inter hU₂_meas)
  have hB₁U₂ : B₁ ∩ U₂ = ⋃ s : Fin m → ℤ, (B₁ ∩ B₂ s) := by
    ext u; simp [B₁, B₂, U₂]
  calc volume (⋃ k : Fin m → ℤ,
          (unitCube (Fin m) ∩
            ((fun u : Fin m → ℝ ↦ u + fun j ↦ -(k j : ℝ)) ⁻¹' B₁)) ∩ U₂)
      ≤ ∑' k : Fin m → ℤ, volume ((unitCube (Fin m) ∩
          ((fun u : Fin m → ℝ ↦ u + fun j ↦ -(k j : ℝ)) ⁻¹' B₁)) ∩ U₂) :=
        measure_iUnion_le _
    _ = ∑' k : Fin m → ℤ, volume
          (((fun v : Fin m → ℝ ↦ v + fun j ↦ (k j : ℝ)) ⁻¹' unitCube (Fin m)) ∩
            (B₁ ∩ U₂)) := tsum_congr hshift_vol
    _ = volume (⋃ k : Fin m → ℤ,
          (((fun v : Fin m → ℝ ↦ v + fun j ↦ (k j : ℝ)) ⁻¹' unitCube (Fin m)) ∩
            (B₁ ∩ U₂))) := (measure_iUnion hdisj hmeas').symm
    _ ≤ volume (B₁ ∩ U₂) := measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)
    _ = volume (⋃ s : Fin m → ℤ, (B₁ ∩ B₂ s)) := by rw [hB₁U₂]
    _ ≤ ∑' s : Fin m → ℤ, volume (B₁ ∩ B₂ s) := measure_iUnion_le _

private lemma volume_rationalTargetSet_one_inter_le_sum_boxes {m q b : ℕ} (hq : 1 ≤ q)
    (r : ℤ) (a : Fin m → ℤ) (δ₁ δ₂ : ℝ) :
    let y : Fin m → ℝ := fun j ↦ (a j : ℝ) / (b : ℝ)
    let S : Finset (Fin m → Fin q) := Finset.univ.filter fun p₀ ↦
      Nat.gcd q (Int.vecGcd fun j ↦ (b : ℤ) * (p₀ j : ℤ) + a j) = 1
    volume (rationalTargetSet 1 m a b (finOneVec (q : ℤ)) δ₁ ∩
        inhomLinearFormSet 1 m y (finOneVec r) δ₂) ≤
      ∑ p₀ ∈ S, ∑' s : Fin m → ℤ,
        (volume : Measure (Fin m → ℝ))
          ({u : Fin m → ℝ | ∀ j, |(q : ℝ) * u j - ((p₀ j : ℕ) : ℝ) - y j| < δ₁} ∩
           {u : Fin m → ℝ | ∀ j, |(r : ℝ) * u j - (s j : ℝ) - y j| < δ₂}) := by
  intro y S
  let U₁ : Set (Fin m → ℝ) := {u | ∃ p : Fin m → ℤ,
    (∀ j, |(q : ℝ) * u j - (p j : ℝ) - y j| < δ₁) ∧
      Nat.gcd q (Int.vecGcd fun j ↦ (b : ℤ) * p j + a j) = 1}
  let U₂ : Set (Fin m → ℝ) := {u | ∃ s : Fin m → ℤ,
    ∀ j, |(r : ℝ) * u j - (s j : ℝ) - y j| < δ₂}
  let B₁ (p₀ : Fin m → Fin q) : Set (Fin m → ℝ) :=
    {u | ∀ j, |(q : ℝ) * u j - ((p₀ j : ℕ) : ℝ) - y j| < δ₁}
  have hU₂_meas : MeasurableSet U₂ := by
    have hset : U₂ = ⋃ s : Fin m → ℤ,
        {u : Fin m → ℝ | ∀ j, |(r : ℝ) * u j - (s j : ℝ) - y j| < δ₂} := by
      ext u; simp [U₂]
    rw [hset]
    exact MeasurableSet.iUnion fun s ↦ measurableSet_rationalShift_box r y (fun j ↦ (s j : ℝ)) δ₂
  have hU₁_meas : MeasurableSet U₁ := by
    have hset : U₁ = ⋃ p : Fin m → ℤ,
        ⋃ (_ : Nat.gcd q (Int.vecGcd fun j ↦ (b : ℤ) * p j + a j) = 1),
          {u : Fin m → ℝ | ∀ j, |(q : ℝ) * u j - (p j : ℝ) - y j| < δ₁} := by
      ext u; simp only [U₁, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨p, h1, h2⟩ ↦ ⟨p, h2, h1⟩, fun ⟨p, h2, h1⟩ ↦ ⟨p, h1, h2⟩⟩
    rw [hset]
    exact MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_rationalShift_box (q : ℤ) y (fun j ↦ (p j : ℝ)) δ₁
  let e : (Fin m → ℝ) ≃ᵐ (Fin 1 × Fin m → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (Equiv.uniqueProd (Fin m) (Fin 1)).symm
  have he_mp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ)
      (Equiv.uniqueProd (Fin m) (Fin 1)).symm
  have he_symm_apply (x : Fin 1 × Fin m → ℝ) (j : Fin m) : e.symm x j = x (0, j) := by
    simp [e, MeasurableEquiv.piCongrLeft]
  have hpre_eq : rationalTargetSet 1 m a b (finOneVec (q : ℤ)) δ₁ ∩
      inhomLinearFormSet 1 m y (finOneVec r) δ₂ =
      e.symm ⁻¹' ((unitCube (Fin m) ∩ U₁) ∩ U₂) := by
    ext x
    have hcube : x ∈ unitCube (Fin 1 × Fin m) ↔ e.symm x ∈ unitCube (Fin m) := by
      simp only [mem_unitCube, Prod.forall, Fin.forall_fin_one, he_symm_apply]
    have hlf (c : ℤ) (j : Fin m) :
        realLinearForm (finOneVec c) x j = (c : ℝ) * e.symm x j := by
      rw [realLinearForm_apply, Fin.sum_univ_one, finOneVec_apply, he_symm_apply]
    simp only [Set.mem_inter_iff, mem_rationalTargetSet, mem_inhomLinearFormSet,
      Set.mem_preimage, coprimeCoordCond_iff, vecGcd_finOneVec, Int.natAbs_natCast,
      hlf, Int.cast_natCast, U₁, U₂, Set.mem_ofPred_eq, hcube, y]
    tauto
  have hvol_eq : volume (rationalTargetSet 1 m a b (finOneVec (q : ℤ)) δ₁ ∩
      inhomLinearFormSet 1 m y (finOneVec r) δ₂) =
      volume ((unitCube (Fin m) ∩ U₁) ∩ U₂) := by
    rw [hpre_eq, he_mp.symm.measure_preimage
      ((measurableSet_unitCube.inter hU₁_meas).inter hU₂_meas).nullMeasurableSet]
  rw [hvol_eq]
  have hsub_union : (unitCube (Fin m) ∩ U₁) ∩ U₂ ⊆
      ⋃ p₀ ∈ S, ⋃ k : Fin m → ℤ,
        (unitCube (Fin m) ∩
          ((fun u : Fin m → ℝ ↦ u + fun j ↦ -(k j : ℝ)) ⁻¹' B₁ p₀)) ∩ U₂ := by
    rintro u ⟨⟨hu_cube, p, hp, hcop⟩, hu₂⟩
    have hq_pos_z : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
    let p₀ : Fin m → Fin q := fun j ↦
      ⟨(p j % (q : ℤ)).toNat, by
        have hlt : p j % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos (p j) hq_pos_z
        have hnn : 0 ≤ p j % (q : ℤ) := Int.emod_nonneg (p j) hq_pos_z.ne'
        omega⟩
    let k : Fin m → ℤ := fun j ↦ p j / (q : ℤ)
    have hp_decomp (j : Fin m) : p j = (p₀ j : ℤ) + (q : ℤ) * k j := by
      have hnn : 0 ≤ p j % (q : ℤ) := Int.emod_nonneg (p j) hq_pos_z.ne'
      have hmod : (p₀ j : ℤ) = p j % (q : ℤ) := by
        change ((p j % (q : ℤ)).toNat : ℤ) = p j % (q : ℤ)
        exact Int.toNat_of_nonneg hnn
      rw [hmod, add_comm]
      exact (Int.mul_ediv_add_emod (p j) (q : ℤ)).symm
    have hp₀_mem : p₀ ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hper := coprimeCoordCond_add_vecGcd_mul (finOneVec (q : ℤ)) a b (fun j ↦ (p₀ j : ℤ)) k
      simp only [coprimeCoordCond_iff, vecGcd_finOneVec, Int.natAbs_natCast] at hper
      have hpeq : (fun j ↦ (b : ℤ) * ((p₀ j : ℤ) + (q : ℤ) * k j) + a j) =
          fun j ↦ (b : ℤ) * p j + a j := funext fun j ↦ by rw [hp_decomp j]
      rw [hpeq] at hper
      exact hper.mp hcop
    refine Set.mem_iUnion₂.mpr ⟨p₀, hp₀_mem, Set.mem_iUnion.mpr ⟨k, ⟨hu_cube, ?_⟩, hu₂⟩⟩
    intro j
    have hval : (q : ℝ) * (u j + -(k j : ℝ)) - ((p₀ j : ℕ) : ℝ) - y j =
        (q : ℝ) * u j - (p j : ℝ) - y j := by
      have hcast : (p j : ℝ) = ((p₀ j : ℕ) : ℝ) + (q : ℝ) * (k j : ℝ) := by
        exact_mod_cast hp_decomp j
      rw [hcast]; ring
    simpa only [Set.mem_preimage, Pi.add_apply, B₁, Set.mem_ofPred_eq, hval] using hp j
  exact (measure_mono hsub_union).trans
    ((measure_biUnion_finset_le S _).trans
      (Finset.sum_le_sum fun p₀ _ ↦ volume_iUnion_unitCube_inter_boxes_le r y δ₁ δ₂ p₀))

/-- One-row pairwise overlap bound (`ENNReal` form) between a rational-shift coprime target set at
denominator `q ≥ 1` and the full inhomogeneous target set at nonzero `r : ℤ` with `r.natAbs < q`,
for a rational shift `j ↦ (a j : ℝ) / (b : ℝ)` with `0 < b` and arbitrary tolerances
`0 ≤ δ₁, δ₂`. -/
theorem volume_rationalTargetSet_one_inter_inhomLinearFormSet_le {m q b : ℕ} (hq : 1 ≤ q)
    (hb : 0 < b) {r : ℤ} (hr0 : r ≠ 0) (hrq : r.natAbs < q) (a : Fin m → ℤ)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    volume (rationalTargetSet 1 m a b (finOneVec (q : ℤ)) δ₁ ∩
        inhomLinearFormSet 1 m (fun j ↦ (a j : ℝ) / (b : ℝ)) (finOneVec r) δ₂) ≤
      ENNReal.ofReal ((8 * (b : ℝ) * δ₁ * δ₂) ^ m) := by
  set g : ℕ := Nat.gcd q r.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r.natAbs hq
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hb_pos_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hg_pos_r : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
  have hr_abs_pos : (0 : ℝ) < (r.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hr0)
  let lam : ℝ := ((b : ℝ) * (q : ℝ) * (r : ℝ)) / (g : ℝ)
  let R₁ : ℝ := (b : ℝ) * (r.natAbs : ℝ) * δ₁ / (g : ℝ)
  let R₂ : ℝ := (b : ℝ) * (q : ℝ) * δ₂ / (g : ℝ)
  let S : Finset (Fin m → Fin q) := Finset.univ.filter fun p₀ ↦
    Nat.gcd q (Int.vecGcd fun j ↦ (b : ℤ) * (p₀ j : ℤ) + a j) = 1
  let J : (Fin m → Fin q) → (Fin m → ℤ) → (Fin m → ℤ) := fun p₀ s j ↦
    ((q / g : ℕ) : ℤ) * ((b : ℤ) * s j + a j) -
      (r / (g : ℤ)) * ((b : ℤ) * (p₀ j : ℤ) + a j)
  let φ : (Fin m → ℤ) → ℝ≥0∞ := fun k ↦
    (volume : Measure (Fin m → ℝ))
      (openCube m R₁ ∩
        ((fun w : Fin m → ℝ ↦ w + fun j ↦ (k j : ℝ)) '' openCube m R₂))
  have hlam_abs : |lam| = ((b : ℝ) * (q : ℝ) * (r.natAbs : ℝ)) / (g : ℝ) := by
    dsimp only [lam]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hb_pos_r, abs_of_pos hq_pos_r,
      abs_of_pos hg_pos_r, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have halg : (|lam|⁻¹) ^ m * ((g ^ m : ℕ) : ℝ) * (8 * R₁ * R₂) ^ m =
      (8 * (b : ℝ) * δ₁ * δ₂) ^ m := by
    rw [Nat.cast_pow, ← mul_pow, ← mul_pow]
    congr 1
    rw [hlam_abs]
    dsimp only [R₁, R₂]
    field_simp [hb_pos_r.ne', hq_pos_r.ne', hr_abs_pos.ne', hg_pos_r.ne']
  calc volume (rationalTargetSet 1 m a b (finOneVec (q : ℤ)) δ₁ ∩
          inhomLinearFormSet 1 m (fun j ↦ (a j : ℝ) / (b : ℝ)) (finOneVec r) δ₂)
      ≤ ∑ p₀ ∈ S, ∑' s : Fin m → ℤ,
          (volume : Measure (Fin m → ℝ))
            ({u : Fin m → ℝ | ∀ j, |(q : ℝ) * u j - ((p₀ j : ℕ) : ℝ) - (a j : ℝ) / (b : ℝ)| < δ₁} ∩
             {u : Fin m → ℝ | ∀ j, |(r : ℝ) * u j - (s j : ℝ) - (a j : ℝ) / (b : ℝ)| < δ₂}) :=
        volume_rationalTargetSet_one_inter_le_sum_boxes hq r a δ₁ δ₂
    _ = ∑ p₀ ∈ S, ∑' s : Fin m → ℤ, ENNReal.ofReal ((|lam|⁻¹) ^ m) * φ (J p₀ s) :=
        Finset.sum_congr rfl fun p₀ _ ↦ tsum_congr fun s ↦
          volume_box_inter_eq_scaled_openCube hq hb hr0 rfl a p₀ s δ₁ δ₂
    _ = ENNReal.ofReal ((|lam|⁻¹) ^ m) * ∑ p₀ ∈ S, ∑' s : Fin m → ℤ, φ (J p₀ s) := by
        simp_rw [ENNReal.tsum_mul_left, ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal ((|lam|⁻¹) ^ m) *
          (((g ^ m : ℕ) : ℝ≥0∞) * ∑' k : {k : Fin m → ℤ // k ≠ 0}, φ k.1) := by
        gcongr
        exact sum_tsum_affine_shift_le hq hb hr0 hrq rfl a φ
    _ ≤ ENNReal.ofReal ((|lam|⁻¹) ^ m) *
          (((g ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((8 * R₁ * R₂) ^ m)) := by
        gcongr
        exact tsum_volume_openCube_inter_add_int_le (by positivity) (by positivity)
    _ = ENNReal.ofReal ((|lam|⁻¹) ^ m * ((g ^ m : ℕ) : ℝ) * (8 * R₁ * R₂) ^ m) := by
        rw [← ENNReal.ofReal_natCast, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal ((8 * (b : ℝ) * δ₁ * δ₂) ^ m) := by rw [halg]

/-- Real-valued one-row pairwise overlap bound between a rational-shift coprime target set at
denominator `q ≥ 1` and the full inhomogeneous target set at nonzero `r : ℤ` with `r.natAbs < q`,
for `0 < b` and `0 ≤ δ₁, δ₂`. -/
theorem volume_real_rationalTargetSet_one_inter_inhomLinearFormSet_le {m q b : ℕ} (hq : 1 ≤ q)
    (hb : 0 < b) {r : ℤ} (hr0 : r ≠ 0) (hrq : r.natAbs < q) (a : Fin m → ℤ)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    volume.real (rationalTargetSet 1 m a b (finOneVec (q : ℤ)) δ₁ ∩
        inhomLinearFormSet 1 m (fun j ↦ (a j : ℝ) / (b : ℝ)) (finOneVec r) δ₂) ≤
      (8 * (b : ℝ) * δ₁ * δ₂) ^ m := by
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (volume_rationalTargetSet_one_inter_inhomLinearFormSet_le hq hb hr0 hrq a hδ₁ hδ₂)

/-- Real-valued one-row pairwise overlap bound between two rational-shift coprime target sets at
denominator `q ≥ 1` and nonzero `r : ℤ` with `r.natAbs < q`, for `0 < b` and `0 ≤ δ₁, δ₂`. -/
theorem volume_real_rationalTargetSet_one_inter_le {m q b : ℕ} (hq : 1 ≤ q) (hb : 0 < b)
    {r : ℤ} (hr0 : r ≠ 0) (hrq : r.natAbs < q) (a : Fin m → ℤ)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    volume.real (rationalTargetSet 1 m a b (finOneVec (q : ℤ)) δ₁ ∩
        rationalTargetSet 1 m a b (finOneVec r) δ₂) ≤
      (8 * (b : ℝ) * δ₁ * δ₂) ^ m := by
  have hfin : volume (rationalTargetSet 1 m a b (finOneVec (q : ℤ)) δ₁ ∩
      inhomLinearFormSet 1 m (fun j ↦ (a j : ℝ) / (b : ℝ)) (finOneVec r) δ₂) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
      (measure_mono (Set.inter_subset_left.trans
        (rationalTargetSet_subset_unitCube 1 m a b (finOneVec (q : ℤ)) δ₁)))
  exact (measureReal_mono (Set.inter_subset_inter_right _
      (rationalTargetSet_subset_inhomLinearFormSet 1 m a b (finOneVec r) δ₂)) hfin).trans
    (volume_real_rationalTargetSet_one_inter_inhomLinearFormSet_le hq hb hr0 hrq a hδ₁ hδ₂)

end RationalOverlap

/-! ### Section 3: Quasi-Independence on Average for Rational Shifts (`2 ≤ n * m`) -/

section RationalQIA

local instance instIsFiniteMeasureVolumeRestrictUnitCube (ι : Type*) [Fintype ι] :
    IsFiniteMeasure ((volume : Measure (ι → ℝ)).restrict (unitCube ι)) :=
  let _ := isProbabilityMeasure_volume_restrict_unitCube ι
  inferInstance

private lemma volume_restrict_unitCube_real_eq {n m : ℕ} {s : Set (Fin n × Fin m → ℝ)}
    (hs_meas : MeasurableSet s) (hs_sub : s ⊆ unitCube (Fin n × Fin m)) :
    (volume.restrict (unitCube (Fin n × Fin m))).real s = volume.real s := by
  rw [Measure.real, Measure.real, Measure.restrict_apply hs_meas, Set.inter_eq_left.mpr hs_sub]

private lemma volume_real_rationalTargetSet_inter_le_of_areParallel_lt {n m b : ℕ} (hb : 0 < b)
    (a : Fin m → ℤ) {q r : Fin n → ℤ} (hq0 : q ≠ 0) (hr0 : r ≠ 0) (hpar : Int.AreParallel q r)
    (hlt : Int.supNorm r < Int.supNorm q) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₁_half : δ₁ ≤ 1 / 2)
    (hδ₂ : 0 ≤ δ₂) (hδ₂_half : δ₂ ≤ 1 / 2) :
    volume.real (rationalTargetSet n m a b q δ₁ ∩ rationalTargetSet n m a b r δ₂) ≤
      (2 * (b : ℝ)) ^ m *
        (volume.real (inhomLinearFormSet n m (fun j ↦ (a j : ℝ) / (b : ℝ)) q δ₁) *
         volume.real (inhomLinearFormSet n m (fun j ↦ (a j : ℝ) / (b : ℝ)) r δ₂)) := by
  let y : Fin m → ℝ := fun j ↦ (a j : ℝ) / (b : ℝ)
  let k : Fin n → ℤ := Int.primVec q
  have hk_gcd : Int.vecGcd k = 1 :=
    (Module.isUnimodular_int_pi_iff_vecGcd_eq_one _).mp (Int.isUnimodular_primVec_of_ne_zero hq0)
  have hq_gcd_pos : 0 < Int.vecGcd q := Int.vecGcd_pos_iff.mpr hq0
  have hr_gcd_pos : 0 < Int.vecGcd r := Int.vecGcd_pos_iff.mpr hr0
  have hq_eq : q = (Int.vecGcd q : ℤ) • k := (Int.vecGcd_smul_primVec q).symm
  obtain ⟨e, he0, hr_eq⟩ : ∃ e : ℤ, e ≠ 0 ∧ r = e • k := by
    rcases (Int.areParallel_iff_primVec_eq_or_neg hq0 hr0).mp hpar with hpos | hneg
    · exact ⟨(Int.vecGcd r : ℤ), Nat.cast_ne_zero.mpr hr_gcd_pos.ne',
        by dsimp only [k]; rw [hpos, Int.vecGcd_smul_primVec]⟩
    · exact ⟨-(Int.vecGcd r : ℤ), neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hr_gcd_pos.ne'),
        by dsimp only [k]; rw [hneg, smul_neg, neg_smul, neg_neg, Int.vecGcd_smul_primVec]⟩
  have he_lt : e.natAbs < Int.vecGcd q := by
    rw [Int.supNorm_eq_vecGcd_mul_supNorm_primVec q, hr_eq, Int.supNorm_smul] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hred : volume.real (rationalTargetSet n m a b q δ₁ ∩ rationalTargetSet n m a b r δ₂) =
      volume.real (rationalTargetSet 1 m a b (finOneVec (Int.vecGcd q : ℤ)) δ₁ ∩
        rationalTargetSet 1 m a b (finOneVec e) δ₂) := by
    simp only [rationalTargetSet_def]
    conv_lhs => rw [hq_eq, hr_eq]
    exact volume_real_coprimeTargetSet_inter_eq_one_dim hk_gcd (Int.vecGcd q : ℤ) e
      a a b b y y δ₁ δ₂
  rw [hred, volume_real_inhomLinearFormSet _ hq0 hδ₁ hδ₁_half,
    volume_real_inhomLinearFormSet _ hr0 hδ₂ hδ₂_half]
  refine (volume_real_rationalTargetSet_one_inter_le hq_gcd_pos hb he0 he_lt a hδ₁ hδ₂).trans_eq ?_
  rw [← mul_pow, ← mul_pow]
  congr 1; ring

private lemma eq_or_eq_neg_of_areParallel_of_supNorm_eq {n : ℕ} {q r : Fin n → ℤ} (hq0 : q ≠ 0)
    (hr0 : r ≠ 0) (hpar : Int.AreParallel q r) (heq : Int.supNorm q = Int.supNorm r) :
    r = q ∨ r = -q := by
  have hk_pos : 0 < Int.supNorm (Int.primVec q) :=
    Int.supNorm_pos_of_ne_zero (Int.vecGcd_pos_iff.mp
      (((Module.isUnimodular_int_pi_iff_vecGcd_eq_one _).mp
        (Int.isUnimodular_primVec_of_ne_zero hq0)) ▸ Nat.zero_lt_one))
  rcases (Int.areParallel_iff_primVec_eq_or_neg hq0 hr0).mp hpar with hpos | hneg
  · left
    have hgcd : Int.vecGcd q = Int.vecGcd r := by
      rw [Int.supNorm_eq_vecGcd_mul_supNorm_primVec q, Int.supNorm_eq_vecGcd_mul_supNorm_primVec r,
        ← hpos] at heq
      exact Nat.eq_of_mul_eq_mul_right hk_pos heq
    rw [← Int.vecGcd_smul_primVec q, ← Int.vecGcd_smul_primVec r, hgcd, hpos]
  · right
    have hgcd : Int.vecGcd q = Int.vecGcd r := by
      have hsup_eq : Int.supNorm (Int.primVec r) = Int.supNorm (Int.primVec q) := by
        rw [hneg, Int.supNorm_neg]
      rw [Int.supNorm_eq_vecGcd_mul_supNorm_primVec q, Int.supNorm_eq_vecGcd_mul_supNorm_primVec r,
        hsup_eq] at heq
      exact Nat.eq_of_mul_eq_mul_right hk_pos heq
    rw [← Int.vecGcd_smul_primVec q, ← Int.vecGcd_smul_primVec r, hgcd, hneg, smul_neg, neg_neg]

private lemma volume_real_rationalTargetSet_pair_le {n m b : ℕ} (hb : 0 < b) (a : Fin m → ℤ)
    {q r : Fin n → ℤ} (hq0 : q ≠ 0) (hr0 : r ≠ 0) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₁_half : δ₁ ≤ 1 / 2)
    (hδ₂ : 0 ≤ δ₂) (hδ₂_half : δ₂ ≤ 1 / 2) :
    volume.real (rationalTargetSet n m a b q δ₁ ∩ rationalTargetSet n m a b r δ₂) ≤
      (if r = q ∨ r = -q then volume.real (rationalTargetSet n m a b q δ₁) else 0) +
      (2 * (b : ℝ)) ^ m *
        (volume.real (inhomLinearFormSet n m (fun j ↦ (a j : ℝ) / (b : ℝ)) q δ₁) *
         volume.real (inhomLinearFormSet n m (fun j ↦ (a j : ℝ) / (b : ℝ)) r δ₂)) := by
  by_cases hdiag : r = q ∨ r = -q
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdiag h]
    have hfin : volume (rationalTargetSet n m a b q δ₁) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
        (measure_mono (rationalTargetSet_subset_unitCube n m a b q δ₁))
    have hle : volume.real (rationalTargetSet n m a b q δ₁ ∩ rationalTargetSet n m a b r δ₂) ≤
        volume.real (rationalTargetSet n m a b q δ₁) :=
      measureReal_mono Set.inter_subset_left hfin
    have hnn : 0 ≤ (2 * (b : ℝ)) ^ m *
        (volume.real (inhomLinearFormSet n m (fun j ↦ (a j : ℝ) / (b : ℝ)) q δ₁) *
         volume.real (inhomLinearFormSet n m (fun j ↦ (a j : ℝ) / (b : ℝ)) r δ₂)) := by
      exact mul_nonneg (by positivity) (mul_nonneg measureReal_nonneg measureReal_nonneg)
    linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdiag, zero_add]
    by_cases hpar : Int.AreParallel q r
    · rcases lt_trichotomy (Int.supNorm r) (Int.supNorm q) with hlt | heq | hgt
      · exact volume_real_rationalTargetSet_inter_le_of_areParallel_lt hb a hq0 hr0 hpar hlt
          hδ₁ hδ₁_half hδ₂ hδ₂_half
      · exact False.elim (hdiag (eq_or_eq_neg_of_areParallel_of_supNorm_eq hq0 hr0 hpar heq.symm))
      · rw [Set.inter_comm, mul_comm (volume.real (inhomLinearFormSet _ _ _ q _))]
        exact volume_real_rationalTargetSet_inter_le_of_areParallel_lt hb a hr0 hq0
          (Int.areParallel_symm hpar) hgt hδ₂ hδ₂_half hδ₁ hδ₁_half
    · have hnp : volume.real (rationalTargetSet n m a b q δ₁ ∩ rationalTargetSet n m a b r δ₂) ≤
          volume.real (inhomLinearFormSet n m (fun j ↦ (a j : ℝ) / (b : ℝ)) q δ₁) *
          volume.real (inhomLinearFormSet n m (fun j ↦ (a j : ℝ) / (b : ℝ)) r δ₂) :=
        volume_real_coprimeTargetSet_inter_le_of_not_areParallel a a b b
          (fun j ↦ (a j : ℝ) / (b : ℝ)) (fun j ↦ (a j : ℝ) / (b : ℝ)) hpar δ₁ δ₂
      have h1 : (1 : ℝ) ≤ (2 * (b : ℝ)) ^ m := by
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        exact one_le_pow₀ (by linarith)
      exact hnp.trans (le_mul_of_one_le_left (mul_nonneg measureReal_nonneg measureReal_nonneg) h1)

/-- Divergence of the cumulative shell measure sum of `rationalTargetSet` over
`Int.shellFinset (Fin n)` when `2 ≤ n * m`, `Nat.gcd (Int.vecGcd a) b = 1`, `0 ≤ ψ q < 1 / 2` on
positive integers, and `∑ (q + 1)^(n - 1) * ψ (q + 1)^m` diverges. -/
theorem tendsto_shellMeasureSum_rationalTargetSet {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hnm : 2 ≤ n * m) (a : Fin m → ℤ) (b : ℕ) (hab : Nat.gcd (Int.vecGcd a) b = 1)
    {ψ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q ∧ ψ q < 1 / 2)
    (hdiv : ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m) :
    Filter.Tendsto
      (ProbabilityTheory.shellMeasureSum (volume.restrict (unitCube (Fin n × Fin m)))
        (Int.shellFinset (Fin n)) (fun q ↦ rationalTargetSet n m a b q (ψ (Int.supNorm q))))
      Filter.atTop Filter.atTop := by
  have hnn : ∀ q : ℕ, 0 ≤ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m := fun q ↦
    mul_nonneg (by positivity) (pow_nonneg (hψ (q + 1) (Nat.succ_pos q)).1 m)
  have hrange : Filter.Tendsto
      (fun Q : ℕ ↦ ∑ q ∈ Finset.range Q, ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m)
      Filter.atTop Filter.atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp hdiv
  have hIcc_eq (Q : ℕ) :
      ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (n - 1) * (ψ q) ^ m =
        ∑ q ∈ Finset.range Q, ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m := by
    have hbij : Finset.Icc 1 Q = (Finset.range Q).image (· + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, hQ⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩
    rw [hbij, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  have hlower (Q : ℕ) :
      ((1 / 4 : ℝ) * (2 : ℝ) ^ m) *
          ∑ q ∈ Finset.range Q, ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m ≤
        ProbabilityTheory.shellMeasureSum (volume.restrict (unitCube (Fin n × Fin m)))
          (Int.shellFinset (Fin n))
          (fun q ↦ rationalTargetSet n m a b q (ψ (Int.supNorm q))) Q := by
    rw [← hIcc_eq Q, ProbabilityTheory.shellMeasureSum_def]
    have hcomp := (sum_volume_coprimeTargetSet_comparable hn hm hnm hψ (fun _ ↦ a) (fun _ ↦ b)
      (fun _ j ↦ (a j : ℝ) / (b : ℝ)) (fun _ _ ↦ hab) Q).1
    refine hcomp.trans_eq (Finset.sum_congr rfl fun q _ ↦ ?_)
    rw [← rationalTargetSet_def,
      volume_restrict_unitCube_real_eq (measurableSet_rationalTargetSet _ _ _ _ _ _)
        (rationalTargetSet_subset_unitCube _ _ _ _ _ _)]
  exact tendsto_atTop_mono hlower (Filter.Tendsto.const_mul_atTop (by positivity) hrange)

/-- Quasi-independence on average for the rational-shift coprime target family
`q ↦ rationalTargetSet n m a b q (ψ (Int.supNorm q))` over `Int.shellFinset (Fin n)` whenever
`2 ≤ n * m`, `0 < b`, `Nat.gcd (Int.vecGcd a) b = 1`, `0 ≤ ψ q < 1 / 2` on positive integers, and
`∑ (q + 1)^(n - 1) * ψ (q + 1)^m` diverges. -/
theorem isShellQuasiIndepOnAverage_rationalTargetSet {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hnm : 2 ≤ n * m) (a : Fin m → ℤ) {b : ℕ} (hb : 0 < b) (hab : Nat.gcd (Int.vecGcd a) b = 1)
    {ψ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q ∧ ψ q < 1 / 2)
    (hdiv : ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m) :
    ProbabilityTheory.IsShellQuasiIndepOnAverage
      (volume.restrict (unitCube (Fin n × Fin m)))
      (Int.shellFinset (Fin n))
      (fun q ↦ rationalTargetSet n m a b q (ψ (Int.supNorm q))) := by
  classical
  let ν := volume.restrict (unitCube (Fin n × Fin m))
  let B : (Fin n → ℤ) → Set (Fin n × Fin m → ℝ) :=
    fun q ↦ rationalTargetSet n m a b q (ψ (Int.supNorm q))
  let A : (Fin n → ℤ) → Set (Fin n × Fin m → ℝ) :=
    fun q ↦ inhomLinearFormSet n m (fun j ↦ (a j : ℝ) / (b : ℝ)) q (ψ (Int.supNorm q))
  have hdiv_S : Filter.Tendsto (ProbabilityTheory.shellMeasureSum ν (Int.shellFinset (Fin n)) B)
      Filter.atTop Filter.atTop :=
    tendsto_shellMeasureSum_rationalTargetSet hn hm hnm a b hab hψ hdiv
  let K : ℝ := ((8 * n * 3 ^ (n - 1) : ℕ) : ℝ)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  let C : ℝ := 2 + (2 * (b : ℝ)) ^ m * K ^ 2
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ProbabilityTheory.isShellQuasiIndepOnAverage_of_eventually_pairSum_le
    (fun _ _ q _ ↦ measurableSet_rationalTargetSet _ _ _ _ _ _) hdiv_S hC_pos ?_
  filter_upwards [hdiv_S.eventually_ge_atTop 1] with Q hSQ1
  let IQ := ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin n)) Q
  have hmem_pos : ∀ q ∈ IQ, 1 ≤ Int.supNorm q := fun q hq ↦ by
    obtain ⟨k, hk, hqk⟩ := ProbabilityTheory.mem_shellIndexBall.mp hq
    rw [Int.mem_shellFinset.mp hqk]
    exact (Finset.mem_Icc.mp hk).1
  have hmem_ne : ∀ q ∈ IQ, q ≠ 0 := fun q hq h0 ↦ by
    have h1 := hmem_pos q hq; rw [h0, Int.supNorm_zero] at h1; omega
  have hS_B : ProbabilityTheory.shellMeasureSum ν (Int.shellFinset (Fin n)) B Q =
      ∑ q ∈ IQ, volume.real (B q) := by
    rw [ProbabilityTheory.shellMeasureSum_def]
    exact Finset.sum_congr rfl fun q _ ↦
      volume_restrict_unitCube_real_eq (measurableSet_rationalTargetSet _ _ _ _ _ _)
        (rationalTargetSet_subset_unitCube _ _ _ _ _ _)
  have hV_B : ProbabilityTheory.shellPairMeasureSum ν (Int.shellFinset (Fin n)) B Q =
      ∑ q ∈ IQ, ∑ r ∈ IQ, volume.real (B q ∩ B r) := by
    rw [ProbabilityTheory.shellPairMeasureSum_def]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦
      volume_restrict_unitCube_real_eq
        ((measurableSet_rationalTargetSet _ _ _ _ _ _).inter
          (measurableSet_rationalTargetSet _ _ _ _ _ _))
        (Set.inter_subset_left.trans (rationalTargetSet_subset_unitCube _ _ _ _ _ _))
  have hSA_le : ∑ q ∈ IQ, volume.real (A q) ≤ K * ∑ q ∈ IQ, volume.real (B q) := by
    have hcomp := (sum_volume_coprimeTargetSet_comparable_inhom hn hm hnm hψ (fun _ ↦ a) (fun _ ↦ b)
      (fun _ j ↦ (a j : ℝ) / (b : ℝ)) (fun _ _ ↦ hab) Q).1
    rw [one_div, inv_mul_le_iff₀ hK_pos] at hcomp
    simpa only [rationalTargetSet_def, A, B, IQ] using hcomp
  have hdiag_sum :
      ∑ q ∈ IQ, ∑ r ∈ IQ, (if r = q ∨ r = -q then volume.real (B q) else 0) ≤
        2 * ∑ q ∈ IQ, volume.real (B q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (IQ.filter fun r ↦ r = q ∨ r = -q).card ≤ 2 :=
      (Finset.card_le_card (show (IQ.filter fun r ↦ r = q ∨ r = -q) ⊆ {q, -q} by
        intro r hr
        rcases (Finset.mem_filter.mp hr).2 with rfl | rfl <;> simp)).trans Finset.card_le_two
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) measureReal_nonneg
  have hoff_sum :
      ∑ q ∈ IQ, ∑ r ∈ IQ, (2 * (b : ℝ)) ^ m * (volume.real (A q) * volume.real (A r)) =
        (2 * (b : ℝ)) ^ m * (∑ q ∈ IQ, volume.real (A q)) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hpair_le : ∑ q ∈ IQ, ∑ r ∈ IQ, volume.real (B q ∩ B r) ≤
      2 * ∑ q ∈ IQ, volume.real (B q) +
        (2 * (b : ℝ)) ^ m * (∑ q ∈ IQ, volume.real (A q)) ^ 2 := by
    calc ∑ q ∈ IQ, ∑ r ∈ IQ, volume.real (B q ∩ B r)
        ≤ ∑ q ∈ IQ, ∑ r ∈ IQ,
            ((if r = q ∨ r = -q then volume.real (B q) else 0) +
              (2 * (b : ℝ)) ^ m * (volume.real (A q) * volume.real (A r))) :=
          Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun r hr ↦ by
            have hψq := hψ (Int.supNorm q) (hmem_pos q hq)
            have hψr := hψ (Int.supNorm r) (hmem_pos r hr)
            exact volume_real_rationalTargetSet_pair_le hb a (hmem_ne q hq) (hmem_ne r hr)
              hψq.1 hψq.2.le hψr.1 hψr.2.le
      _ = (∑ q ∈ IQ, ∑ r ∈ IQ, (if r = q ∨ r = -q then volume.real (B q) else 0)) +
            ∑ q ∈ IQ, ∑ r ∈ IQ, (2 * (b : ℝ)) ^ m * (volume.real (A q) * volume.real (A r)) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ 2 * ∑ q ∈ IQ, volume.real (B q) +
            (2 * (b : ℝ)) ^ m * (∑ q ∈ IQ, volume.real (A q)) ^ 2 := by
          rw [hoff_sum]; exact add_le_add_left hdiag_sum _
  rw [hV_B, hS_B]
  rw [hS_B] at hSQ1
  have hSA_sq : (∑ q ∈ IQ, volume.real (A q)) ^ 2 ≤ K ^ 2 * (∑ q ∈ IQ, volume.real (B q)) ^ 2 := by
    have hnnA : 0 ≤ ∑ q ∈ IQ, volume.real (A q) := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    calc (∑ q ∈ IQ, volume.real (A q)) ^ 2
        ≤ (K * ∑ q ∈ IQ, volume.real (B q)) ^ 2 := sq_le_sq' (by linarith) hSA_le
      _ = K ^ 2 * (∑ q ∈ IQ, volume.real (B q)) ^ 2 := mul_pow K _ 2
  have hS_sq : ∑ q ∈ IQ, volume.real (B q) ≤ (∑ q ∈ IQ, volume.real (B q)) ^ 2 := by
    nlinarith
  have h2b_nn : 0 ≤ (2 * (b : ℝ)) ^ m := by positivity
  calc ∑ q ∈ IQ, ∑ r ∈ IQ, volume.real (B q ∩ B r)
      ≤ 2 * ∑ q ∈ IQ, volume.real (B q) +
          (2 * (b : ℝ)) ^ m * (∑ q ∈ IQ, volume.real (A q)) ^ 2 := hpair_le
    _ ≤ 2 * (∑ q ∈ IQ, volume.real (B q)) ^ 2 +
          (2 * (b : ℝ)) ^ m * (K ^ 2 * (∑ q ∈ IQ, volume.real (B q)) ^ 2) :=
        add_le_add (by linarith) (mul_le_mul_of_nonneg_left hSA_sq h2b_nn)
    _ = C * (∑ q ∈ IQ, volume.real (B q)) ^ 2 := by dsimp only [C]; ring

end RationalQIA

/-! ### Section 4: Non-Vacuity Witnesses -/

section Witnesses

/-- Positive membership witness for `rationalTargetSet 1 2` at the reduced rational shift
`(1 / 2, 0)`: the point `(1 / 4, 0)` belongs to `rationalTargetSet 1 2 ![1, 0] 2 (finOneVec 2)
(1 / 4)` via `p = 0`, since `gcd(2, gcd(1, 0)) = 1`. -/
theorem mem_rationalTargetSet_fin_one_two :
    (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (1 / 4 : ℝ) else 0) ∈
      rationalTargetSet 1 2 ![1, 0] 2 (finOneVec 2) (1 / 4) := by
  rw [mem_rationalTargetSet]
  refine ⟨mem_unitCube.mpr fun p ↦ ?_, 0, fun j ↦ ?_, ?_⟩
  · by_cases h : p.2 = 0 <;> simp [h]
    norm_num
  · rw [realLinearForm_apply, Fin.sum_univ_one, finOneVec_apply]
    fin_cases j <;> simp
    norm_num
  · rw [coprimeCoordCond_iff, vecGcd_finOneVec]
    have hvec : (fun j : Fin 2 ↦ ((2 : ℕ) : ℤ) * (0 : Fin 2 → ℤ) j + (![1, 0] : Fin 2 → ℤ) j) =
        ![1, 0] := funext fun j ↦ by fin_cases j <;> simp
    have hgcd : Int.vecGcd (![1, 0] : Fin 2 → ℤ) = 1 :=
      Nat.dvd_antisymm (by simpa using Int.vecGcd_dvd_natAbs (![1, 0] : Fin 2 → ℤ) 0)
        (Nat.one_dvd _)
    rw [hvec, hgcd]; decide

/-- Negative membership witness for `rationalTargetSet 1 2` at the reduced rational shift
`(1 / 2, 0)`: the point `(1 / 2, 0)` belongs to the unrestricted inhomogeneous target set at
`q = finOneVec 3` and `δ = 1 / 4`, yet is excluded from `rationalTargetSet 1 2 ![1, 0] 2
(finOneVec 3) (1 / 4)` because the unique approximating integer vector `p = ![1, 0]` satisfies
`2 * p + ![1, 0] = ![3, 0]`, giving `gcd(3, 3) = 3 ≠ 1`. -/
theorem notMem_rationalTargetSet_fin_one_two :
    (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (1 / 2 : ℝ) else 0) ∉
      rationalTargetSet 1 2 ![1, 0] 2 (finOneVec 3) (1 / 4) := by
  rw [mem_rationalTargetSet]
  rintro ⟨_, p, hp, hcop⟩
  have h0 := hp 0
  have h1 := hp 1
  rw [realLinearForm_apply, Fin.sum_univ_one, finOneVec_apply] at h0 h1
  simp only [↓reduceIte, Matrix.cons_val_zero, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero, zero_div, sub_zero] at h0 h1
  have h1' : |(p 1 : ℝ)| < 1 / 4 := by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [hne, ↓reduceIte, mul_zero, zero_sub, abs_neg] at h1
    exact h1
  have hp0 : p 0 = 1 := by
    have hlt : |(1 : ℝ) - (p 0 : ℝ)| < 1 := by
      have : (3 : ℝ) * (1 / 2 : ℝ) - (p 0 : ℝ) - 1 / 2 = 1 - (p 0 : ℝ) := by ring
      rw [this] at h0; linarith
    rcases abs_lt.mp (by exact_mod_cast hlt : |(1 : ℤ) - p 0| < 1) with ⟨_, _⟩
    omega
  have hp1 : p 1 = 0 := by
    have hlt : |(p 1 : ℝ)| < 1 := by linarith
    rcases abs_lt.mp (by exact_mod_cast hlt : |p 1| < 1) with ⟨_, _⟩
    omega
  rw [coprimeCoordCond_iff, vecGcd_finOneVec] at hcop
  have hvec : (fun j : Fin 2 ↦ ((2 : ℕ) : ℤ) * p j + (![1, 0] : Fin 2 → ℤ) j) = ![3, 0] :=
    funext fun j ↦ by fin_cases j <;> simp [hp0, hp1]
  have hgcd : Int.vecGcd (![3, 0] : Fin 2 → ℤ) = 3 :=
    Nat.dvd_antisymm (by simpa using Int.vecGcd_dvd_natAbs (![3, 0] : Fin 2 → ℤ) 0)
      (Int.dvd_vecGcd_iff.mpr fun j ↦ by fin_cases j <;> decide)
  rw [hvec, hgcd] at hcop
  norm_num at hcop

end Witnesses

end Papers.arxiv_2411_07932
