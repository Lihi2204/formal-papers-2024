module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Popławski, "All iterated function
   systems are Lipschitz up to an equivalent metric", arXiv:2405.16977,
   https://arxiv.org/abs/2405.16977. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16977.Defs
public import Papers.arxiv_2405_16977.Remetrization

/-!
# Generalized Joint Spectral Radius and Jachymski's Theorem

This module formalizes Section 4 of Michał Popławski's preprint
*All iterated function systems are Lipschitz up to an equivalent metric* (`arXiv:2405.16977`):
submultiplicativity of the family Lipschitz constant $L_d(\mathcal{F})$, existence of the
generalized joint spectral radius limit $r_d(\mathcal{F}) = \lim_{n \to \infty}
L_d(\mathcal{F}^{n+1})^{1/(n+1)}$ via Fekete's submultiplicative argument, Jachymski's
rematrization criterion ($r_d(\mathcal{F}) < 1$ if and only if $\mathcal{F}$ is uniformly
contractive in a Lipschitz equivalent metric), and the spectral radius bound
$r_\rho(\mathcal{F}) \le 1 + \varepsilon$ for $\rho = \rho_{\mathcal{F},\varepsilon}$.

## Main declarations

* `Papers.arxiv_2405_16977.familyLipConst_familyComp_le`,
  `Papers.arxiv_2405_16977.familyLipConst_familyPow_add_le`,
  `Papers.arxiv_2405_16977.familyLipConst_familyPow_le_pow`: submultiplicativity of the family
  Lipschitz constant under composition and iterates.
* `Papers.arxiv_2405_16977.genJointSpectralRadius_eq_iInf`,
  `Papers.arxiv_2405_16977.tendsto_familyLipConst_rpow`: Fekete's limit identity
  $r_d(\mathcal{F}) = \inf_{n \ge 0} L_d(\mathcal{F}^{n+1})^{1/(n+1)} =
  \lim_{n \to \infty} L_d(\mathcal{F}^{n+1})^{1/(n+1)}$ when $L_d(\mathcal{F}) < \infty$.
* `Papers.arxiv_2405_16977.jachymski_corollary_3_4`: Jachymski's theorem characterizing
  $r_d(\mathcal{F}) < 1$ via Lipschitz equivalent metrics.
* `Papers.arxiv_2405_16977.familyLipConst_familyPow_remetrizeMetric_le`,
  `Papers.arxiv_2405_16977.genJointSpectralRadius_remetrizeMetric_le`: Remark 4.6 of
  Popławski (`arXiv:2405.16977`) bounding $r_\rho(\mathcal{F}) \le 1 + \varepsilon$.

## Source correspondence

* Section 4 (`main.tex`, lines 264–281): generalized joint
  spectral radius, Jachymski's theorem (`\cite[Corollary 3.4]{JJ}`), and Remark 4.6.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_16977

section Submultiplicativity

variable {X : Type*} [MetricSpace X]

private theorem lipConst_eq_zero_iff (f : X → X) :
    lipConst f = 0 ↔ ∀ x y : X, f x = f y := by
  have h0 : (0 : ℝ≥0∞) = ENNReal.ofReal 0 := ENNReal.ofReal_zero.symm
  rw [← nonpos_iff_eq_zero, h0, lipConst_le_ofReal_iff le_rfl]
  simp

private theorem lipConst_comp_le (f g : X → X) :
    lipConst (f ∘ g) ≤ lipConst f * lipConst g := by
  rcases eq_top_or_lt_top (lipConst f) with hf | hf
  · rw [hf]
    by_cases hg0 : lipConst g = 0
    · rw [hg0, mul_zero]
      exact le_of_eq ((lipConst_eq_zero_iff (f ∘ g)).mpr fun x y ↦ by
        simp [(lipConst_eq_zero_iff g).mp hg0 x y])
    · rw [ENNReal.top_mul hg0]; exact le_top
  · rcases eq_top_or_lt_top (lipConst g) with hg | hg
    · rw [hg]
      by_cases hf0 : lipConst f = 0
      · rw [hf0, zero_mul]
        exact le_of_eq ((lipConst_eq_zero_iff (f ∘ g)).mpr fun x y ↦ by
          simp [(lipConst_eq_zero_iff f).mp hf0 (g x) (g y)])
      · rw [ENNReal.mul_top hf0]; exact le_top
    · set Cf : ℝ := (lipConst f).toReal
      set Cg : ℝ := (lipConst g).toReal
      have hCf : 0 ≤ Cf := ENNReal.toReal_nonneg
      have hCg : 0 ≤ Cg := ENNReal.toReal_nonneg
      have hf_le : ∀ x y : X, dist (f x) (f y) ≤ Cf * dist x y := by
        rw [← lipConst_le_ofReal_iff hCf, ENNReal.ofReal_toReal hf.ne]
      have hg_le : ∀ x y : X, dist (g x) (g y) ≤ Cg * dist x y := by
        rw [← lipConst_le_ofReal_iff hCg, ENNReal.ofReal_toReal hg.ne]
      rw [← ENNReal.ofReal_toReal hf.ne, ← ENNReal.ofReal_toReal hg.ne,
        ← ENNReal.ofReal_mul hCf, lipConst_le_ofReal_iff (mul_nonneg hCf hCg)]
      intro x y
      calc dist (f (g x)) (f (g y))
        _ ≤ Cf * dist (g x) (g y) := hf_le (g x) (g y)
        _ ≤ Cf * (Cg * dist x y) := mul_le_mul_of_nonneg_left (hg_le x y) hCf
        _ = (Cf * Cg) * dist x y := by ring

/-- Submultiplicativity of `familyLipConst` under family composition:
$L_d(\mathcal{F} \circ \mathcal{G}) \le L_d(\mathcal{F}) \cdot L_d(\mathcal{G})$. -/
theorem familyLipConst_familyComp_le (ℱ 𝒢 : Set (X → X)) :
    familyLipConst (familyComp ℱ 𝒢) ≤ familyLipConst ℱ * familyLipConst 𝒢 := by
  rw [familyLipConst_def]
  refine iSup₂_le fun h hh ↦ ?_
  rcases mem_familyComp.mp hh with ⟨f, hf, g, hg, rfl⟩
  have hf_le : lipConst f ≤ familyLipConst ℱ := by
    rw [familyLipConst_def]; exact le_iSup₂ (f := fun u (_ : u ∈ ℱ) ↦ lipConst u) f hf
  have hg_le : lipConst g ≤ familyLipConst 𝒢 := by
    rw [familyLipConst_def]; exact le_iSup₂ (f := fun u (_ : u ∈ 𝒢) ↦ lipConst u) g hg
  exact (lipConst_comp_le f g).trans (mul_le_mul' hf_le hg_le)

private theorem familyComp_assoc {Y : Type*} (ℱ 𝒢 ℋ : Set (Y → Y)) :
    familyComp (familyComp ℱ 𝒢) ℋ = familyComp ℱ (familyComp 𝒢 ℋ) := by
  ext k
  simp only [mem_familyComp]
  constructor
  · rintro ⟨_, ⟨f, hf, g, hg, rfl⟩, h, hh, rfl⟩
    exact ⟨f, hf, g ∘ h, ⟨g, hg, h, hh, rfl⟩, Function.comp_assoc f g h⟩
  · rintro ⟨f, hf, _, ⟨g, hg, h, hh, rfl⟩, rfl⟩
    exact ⟨f ∘ g, ⟨f, hf, g, hg, rfl⟩, h, hh, (Function.comp_assoc f g h).symm⟩

private theorem singleton_id_familyComp {Y : Type*} (ℱ : Set (Y → Y)) :
    familyComp {id} ℱ = ℱ := by
  ext h
  simp only [mem_familyComp, mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl, g, hg, rfl⟩; exact hg
  · intro hh; exact ⟨id, rfl, h, hh, rfl⟩

private theorem familyPow_add {Y : Type*} (ℱ : Set (Y → Y)) (m n : ℕ) :
    familyPow ℱ (m + n) = familyComp (familyPow ℱ m) (familyPow ℱ n) := by
  induction m with
  | zero => rw [zero_add, familyPow_zero, singleton_id_familyComp]
  | succ m ih => rw [Nat.succ_add, familyPow_succ, ih, ← familyComp_assoc, ← familyPow_succ]

/-- Submultiplicativity of `familyLipConst` on family iterates:
$L_d(\mathcal{F}^{m+n}) \le L_d(\mathcal{F}^m) \cdot L_d(\mathcal{F}^n)$. -/
theorem familyLipConst_familyPow_add_le (ℱ : Set (X → X)) (m n : ℕ) :
    familyLipConst (familyPow ℱ (m + n)) ≤
      familyLipConst (familyPow ℱ m) * familyLipConst (familyPow ℱ n) := by
  rw [familyPow_add]
  exact familyLipConst_familyComp_le (familyPow ℱ m) (familyPow ℱ n)

private theorem familyLipConst_familyPow_zero_le (ℱ : Set (X → X)) :
    familyLipConst (familyPow ℱ 0) ≤ 1 := by
  rw [← ENNReal.ofReal_one, familyLipConst_le_ofReal_iff zero_le_one]
  intro f hf x y
  rw [familyPow_zero, mem_singleton_iff] at hf
  subst hf
  simp

/-- Power bound for `familyLipConst` on family iterates:
$L_d(\mathcal{F}^n) \le L_d(\mathcal{F})^n$. -/
theorem familyLipConst_familyPow_le_pow (ℱ : Set (X → X)) (n : ℕ) :
    familyLipConst (familyPow ℱ n) ≤ (familyLipConst ℱ) ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact familyLipConst_familyPow_zero_le ℱ
  | succ n ih =>
    rw [familyPow_succ, pow_succ']
    exact (familyLipConst_familyComp_le ℱ (familyPow ℱ n)).trans (mul_le_mul' le_rfl ih)

end Submultiplicativity

section SpectralRadiusLimit

variable {X : Type*} [MetricSpace X]

private theorem div_add_mod_comm (a b : ℕ) : a = (a / b) * b + a % b := by
  rw [mul_comm]; exact (Nat.div_add_mod a b).symm

private theorem rpow_nat_add_one_one_div {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ (n + 1)) ^ ((1 : ℝ) / (n + 1)) = x := by
  have hN1 : (↑n + 1 : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast x (n + 1), ← Real.rpow_mul hx, Nat.cast_add, Nat.cast_one,
    mul_one_div_cancel hN1, Real.rpow_one]

private theorem familyLipConst_familyPow_mul_le (ℱ : Set (X → X)) (q m : ℕ) :
    familyLipConst (familyPow ℱ (q * m)) ≤ (familyLipConst (familyPow ℱ m)) ^ q := by
  induction q with
  | zero => rw [zero_mul, pow_zero]; exact familyLipConst_familyPow_zero_le ℱ
  | succ q ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (familyLipConst_familyPow_add_le ℱ (q * m) m).trans (mul_le_mul' ih le_rfl)

private theorem tendsto_one_div_nat_add_one :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0) := by
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private theorem tendsto_div_mul_one_div (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (((n + 1) / (k + 1) : ℕ) : ℝ) * ((1 : ℝ) / (n + 1)))
      atTop (𝓝 ((1 : ℝ) / (k + 1))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h0 : Tendsto (fun n : ℕ ↦ ((k : ℝ) + 1) * ((1 : ℝ) / (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (k : ℝ) + 1)).mul tendsto_one_div_nat_add_one
  have hc : Tendsto (fun _ : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 ((1 : ℝ) / ((k : ℝ) + 1))) :=
    tendsto_const_nhds
  have hlow :
      Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (k + 1)) - ((k : ℝ) + 1) * ((1 : ℝ) / (n + 1)))
        atTop (𝓝 ((1 : ℝ) / (k + 1))) := by
    simpa only [sub_zero] using Filter.Tendsto.sub hc h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hc (fun n ↦ ?_) (fun n ↦ ?_)
  · have hdiv : (n : ℝ) + 1 =
        (((n + 1) / (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) + (((n + 1) % (k + 1) : ℕ) : ℝ) := by
      have h' : ((n + 1 : ℕ) : ℝ) =
          (((n + 1) / (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) + (((n + 1) % (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast div_add_mod_comm (n + 1) (k + 1)
      push_cast at h'; exact h'
    have hrem : (((n + 1) % (k + 1) : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
      have h' : (((n + 1) % (k + 1) : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_lt (n + 1) (Nat.succ_pos k)).le
      push_cast at h'; exact h'
    have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (n : ℝ) + 1 ≤
        ((((n + 1) / (k + 1) : ℕ) : ℝ) + ((k : ℝ) + 1)) * ((k : ℝ) + 1) := by nlinarith
    have h3 : (1 : ℝ) / ((k : ℝ) + 1) ≤
        ((((n + 1) / (k + 1) : ℕ) : ℝ) + ((k : ℝ) + 1)) / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ hk_pos hn_pos]; linarith
    have hring : ((((n + 1) / (k + 1) : ℕ) : ℝ) + ((k : ℝ) + 1)) / ((n : ℝ) + 1) =
        (((n + 1) / (k + 1) : ℕ) : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1)) +
          ((k : ℝ) + 1) * ((1 : ℝ) / ((n : ℝ) + 1)) := by ring
    rw [hring] at h3; linarith
  · have hmul : (((n + 1) / (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      have h' : (((n + 1) / (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (n + 1) (k + 1)
      push_cast at h'; exact h'
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : (((n + 1) / (k + 1) : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ hn_pos hk_pos]; linarith
    rw [div_eq_mul_one_div] at h1; exact h1

private theorem tendsto_rpow_const_atTop_of_ne_top {a : ℝ≥0∞} (ha : a ≠ ⊤)
    {e : ℕ → ℝ} {c : ℝ} (he : Tendsto e atTop (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ a ^ (e n)) atTop (𝓝 (a ^ c)) := by
  by_cases ha0 : a = 0
  · subst ha0
    have hev : (fun n : ℕ ↦ (0 : ℝ≥0∞) ^ (e n)) =ᶠ[atTop] (fun _ : ℕ ↦ (0 : ℝ≥0∞) ^ c) := by
      filter_upwards [(tendsto_order.mp he).1 0 hc] with n hn
      rw [ENNReal.zero_rpow_of_pos hn, ENNReal.zero_rpow_of_pos hc]
    exact tendsto_const_nhds.congr' hev.symm
  · have har_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 ha
    have heq : ∀ x : ℝ, a ^ x = ENNReal.ofReal (Real.exp (Real.log a.toReal * x)) := by
      intro x
      have ha_eq : a ^ x = (ENNReal.ofReal a.toReal) ^ x := by rw [ENNReal.ofReal_toReal ha]
      rw [ha_eq, ENNReal.ofReal_rpow_of_pos har_pos, Real.rpow_def_of_pos har_pos]
    simp_rw [heq]
    have hreal : Tendsto (fun n : ℕ ↦ Real.exp (Real.log a.toReal * e n)) atTop
        (𝓝 (Real.exp (Real.log a.toReal * c))) :=
      (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul he)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal

private theorem limsup_familyLipConst_rpow_le {ℱ : Set (X → X)} (hℱ : familyLipConst ℱ < ⊤)
    (k : ℕ) :
    Filter.limsup (fun n : ℕ ↦ (familyLipConst (familyPow ℱ (n + 1))) ^ ((1 : ℝ) / (n + 1)))
      atTop ≤ (familyLipConst (familyPow ℱ (k + 1))) ^ ((1 : ℝ) / (k + 1)) := by
  set a : ℕ → ℝ≥0∞ := fun m ↦ familyLipConst (familyPow ℱ (m + 1))
  set C : ℝ≥0∞ := max 1 (familyLipConst ℱ)
  have hC_ge_one : 1 ≤ C := le_max_left 1 _
  have hC_ne_zero : C ≠ 0 := (zero_lt_one.trans_le hC_ge_one).ne'
  have hC_ne_top : C ≠ ⊤ := (max_lt ENNReal.one_lt_top hℱ).ne
  have hak_ne_top : a k ≠ ⊤ :=
    (lt_of_le_of_lt (familyLipConst_familyPow_le_pow ℱ (k + 1)) (ENNReal.pow_lt_top hℱ)).ne
  have hbound : ∀ n : ℕ, (a n) ^ ((1 : ℝ) / (n + 1)) ≤
      (a k) ^ ((((n + 1) / (k + 1) : ℕ) : ℝ) * ((1 : ℝ) / (n + 1))) *
        C ^ (((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / (n + 1))) := by
    intro n
    set q : ℕ := (n + 1) / (k + 1)
    set r : ℕ := (n + 1) % (k + 1)
    have hdecomp : n + 1 = q * (k + 1) + r := div_add_mod_comm (n + 1) (k + 1)
    have hr_le : r ≤ k + 1 := (Nat.mod_lt (n + 1) (Nat.succ_pos k)).le
    have han : a n ≤ (a k) ^ q * C ^ (k + 1) := by
      calc a n
        _ = familyLipConst (familyPow ℱ (q * (k + 1) + r)) := by simp only [a, hdecomp]
        _ ≤ familyLipConst (familyPow ℱ (q * (k + 1))) * familyLipConst (familyPow ℱ r) :=
            familyLipConst_familyPow_add_le ℱ (q * (k + 1)) r
        _ ≤ (a k) ^ q * (familyLipConst ℱ) ^ r :=
            mul_le_mul' (familyLipConst_familyPow_mul_le ℱ q (k + 1))
              (familyLipConst_familyPow_le_pow ℱ r)
        _ ≤ (a k) ^ q * C ^ r := mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right 1 _) r)
        _ ≤ (a k) ^ q * C ^ (k + 1) := mul_le_mul' le_rfl (pow_le_pow_right₀ hC_ge_one hr_le)
    have hp : (0 : ℝ) ≤ (1 : ℝ) / (n + 1) := by positivity
    calc (a n) ^ ((1 : ℝ) / (n + 1))
      _ ≤ ((a k) ^ q * C ^ (k + 1)) ^ ((1 : ℝ) / (n + 1)) := ENNReal.rpow_le_rpow han hp
      _ = ((a k) ^ q) ^ ((1 : ℝ) / (n + 1)) * (C ^ (k + 1)) ^ ((1 : ℝ) / (n + 1)) :=
          ENNReal.mul_rpow_of_nonneg _ _ hp
      _ = (a k) ^ ((q : ℝ) * ((1 : ℝ) / (n + 1))) *
            C ^ (((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / (n + 1))) := by
          rw [← ENNReal.rpow_natCast (a k) q, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_natCast C (k + 1), ← ENNReal.rpow_mul]
  have hlim1 : Tendsto
      (fun n : ℕ ↦ (a k) ^ ((((n + 1) / (k + 1) : ℕ) : ℝ) * ((1 : ℝ) / (n + 1))))
      atTop (𝓝 ((a k) ^ ((1 : ℝ) / (k + 1)))) :=
    tendsto_rpow_const_atTop_of_ne_top hak_ne_top (tendsto_div_mul_one_div k) (by positivity)
  have hlim2 : Tendsto (fun n : ℕ ↦ C ^ (((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / (n + 1))))
      atTop (𝓝 1) := by
    have hexp : Tendsto (fun n : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / (n + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := ((k + 1 : ℕ) : ℝ))).mul tendsto_one_div_nat_add_one
    have hcont := tendsto_rpow_const_atTop_of_ne_top hC_ne_top
      (hexp.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
    have heq : ∀ n : ℕ, C ^ (((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / (n + 1))) =
        C ^ (((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / (n + 1)) + 1) * C⁻¹ := by
      intro n
      rw [ENNReal.rpow_add _ _ hC_ne_zero hC_ne_top, ENNReal.rpow_one, mul_assoc,
        ENNReal.mul_inv_cancel hC_ne_zero hC_ne_top, mul_one]
    simp_rw [heq]
    have hmul := ENNReal.Tendsto.mul_const hcont (Or.inr (ENNReal.inv_ne_top.mpr hC_ne_zero))
    simpa only [zero_add, ENNReal.rpow_one, ENNReal.mul_inv_cancel hC_ne_zero hC_ne_top] using hmul
  have hlim : Tendsto
      (fun n : ℕ ↦ (a k) ^ ((((n + 1) / (k + 1) : ℕ) : ℝ) * ((1 : ℝ) / (n + 1))) *
        C ^ (((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / (n + 1))))
      atTop (𝓝 ((a k) ^ ((1 : ℝ) / (k + 1)))) := by
    have h1 : Tendsto
        (fun n : ℕ ↦ (a k) ^ ((((n + 1) / (k + 1) : ℕ) : ℝ) * ((1 : ℝ) / (n + 1))) *
          C ^ (((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / (n + 1))))
        atTop (𝓝 ((a k) ^ ((1 : ℝ) / (k + 1)) * 1)) :=
      ENNReal.Tendsto.mul hlim1 (Or.inr ENNReal.one_ne_top) hlim2 (Or.inl one_ne_zero)
    simpa only [mul_one] using h1
  exact (Filter.limsup_le_limsup (Eventually.of_forall hbound)).trans hlim.limsup_eq.le

/-- **Fekete's limit identity** (`main.tex`, line 265):
when $L_d(\mathcal{F}) < \infty$, the generalized joint spectral radius equals the infimum
$\inf_{n \ge 0} L_d(\mathcal{F}^{n+1})^{1/(n+1)}$. -/
theorem genJointSpectralRadius_eq_iInf {ℱ : Set (X → X)} (hℱ : familyLipConst ℱ < ⊤) :
    genJointSpectralRadius ℱ =
      ⨅ n : ℕ, (familyLipConst (familyPow ℱ (n + 1))) ^ ((1 : ℝ) / (n + 1)) := by
  set u : ℕ → ℝ≥0∞ := fun n ↦ (familyLipConst (familyPow ℱ (n + 1))) ^ ((1 : ℝ) / (n + 1))
  have hinf_le_liminf : (⨅ k : ℕ, u k) ≤ Filter.liminf u atTop :=
    Filter.le_liminf_of_le (h := Eventually.of_forall fun n ↦ iInf_le u n)
  have hlimsup_le_inf : Filter.limsup u atTop ≤ ⨅ k : ℕ, u k :=
    le_iInf fun k ↦ limsup_familyLipConst_rpow_le hℱ k
  rw [genJointSpectralRadius_def]
  exact le_antisymm ((Filter.liminf_le_limsup (f := atTop) (u := u)).trans hlimsup_le_inf)
    hinf_le_liminf

/-- Convergence of the generalized joint spectral radius sequence
$n \mapsto L_d(\mathcal{F}^{n+1})^{1/(n+1)}$ when $L_d(\mathcal{F}) < \infty$. -/
theorem tendsto_familyLipConst_rpow {ℱ : Set (X → X)} (hℱ : familyLipConst ℱ < ⊤) :
    Tendsto (fun n : ℕ ↦ (familyLipConst (familyPow ℱ (n + 1))) ^ ((1 : ℝ) / (n + 1)))
      atTop (𝓝 (genJointSpectralRadius ℱ)) := by
  rw [genJointSpectralRadius_eq_iInf hℱ]
  set u : ℕ → ℝ≥0∞ := fun n ↦ (familyLipConst (familyPow ℱ (n + 1))) ^ ((1 : ℝ) / (n + 1))
  exact tendsto_of_le_liminf_of_limsup_le
    (Filter.le_liminf_of_le (h := Eventually.of_forall fun n ↦ iInf_le u n))
    (le_iInf fun k ↦ limsup_familyLipConst_rpow_le hℱ k)

end SpectralRadiusLimit

section JachymskiTheorem

private noncomputable def jachymskiSupDist {X : Type*} [MetricSpace X]
    (ℱ : Set (X → X)) (n : ℕ) (x y : X) : ℝ :=
  sSup (Set.range (fun f : familyPow ℱ n ↦ dist (f.1 x) (f.1 y)))

private theorem jachymskiSupDist_eq_zero_of_empty {X : Type*} [MetricSpace X]
    (ℱ : Set (X → X)) (n : ℕ) (x y : X) (hne : ¬(familyPow ℱ n).Nonempty) :
    jachymskiSupDist ℱ n x y = 0 := by
  have hemp : Set.range (fun f : familyPow ℱ n ↦ dist (f.1 x) (f.1 y)) = ∅ := by
    ext r; simp only [mem_range, mem_empty_iff_false, iff_false, not_exists]
    rintro f -; exact hne ⟨f.1, f.2⟩
  rw [jachymskiSupDist, hemp, Real.sSup_empty]

private theorem jachymskiSupDist_le_of_lip {X : Type*} [MetricSpace X]
    {ℱ : Set (X → X)} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hL : familyLipConst (familyPow ℱ n) ≤ ENNReal.ofReal B) (x y : X) :
    jachymskiSupDist ℱ n x y ≤ B * dist x y := by
  by_cases hne : (familyPow ℱ n).Nonempty
  · rcases hne with ⟨f₀, hf₀⟩
    refine csSup_le ⟨dist (f₀ x) (f₀ y), ⟨f₀, hf₀⟩, rfl⟩ ?_
    rintro _ ⟨f, rfl⟩; exact (familyLipConst_le_ofReal_iff hB).mp hL f.1 f.2 x y
  · rw [jachymskiSupDist_eq_zero_of_empty ℱ n x y hne]; exact mul_nonneg hB dist_nonneg

private theorem dist_le_jachymskiSupDist {X : Type*} [MetricSpace X]
    {ℱ : Set (X → X)} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hL : familyLipConst (familyPow ℱ n) ≤ ENNReal.ofReal B)
    {f : X → X} (hf : f ∈ familyPow ℱ n) (x y : X) :
    dist (f x) (f y) ≤ jachymskiSupDist ℱ n x y :=
  le_csSup
    ⟨B * dist x y, by rintro _ ⟨g, rfl⟩; exact (familyLipConst_le_ofReal_iff hB).mp hL g.1 g.2 x y⟩
    ⟨⟨f, hf⟩, rfl⟩

private theorem jachymskiSupDist_nonneg {X : Type*} [MetricSpace X]
    {ℱ : Set (X → X)} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hL : familyLipConst (familyPow ℱ n) ≤ ENNReal.ofReal B) (x y : X) :
    0 ≤ jachymskiSupDist ℱ n x y := by
  by_cases hne : (familyPow ℱ n).Nonempty
  · rcases hne with ⟨f, hf⟩; exact dist_nonneg.trans (dist_le_jachymskiSupDist hB hL hf x y)
  · rw [jachymskiSupDist_eq_zero_of_empty ℱ n x y hne]

private theorem jachymskiSupDist_self {X : Type*} [MetricSpace X]
    (ℱ : Set (X → X)) (n : ℕ) (x : X) :
    jachymskiSupDist ℱ n x x = 0 := by
  by_cases hne : (familyPow ℱ n).Nonempty
  · rcases hne with ⟨f₀, hf₀⟩
    have hrange : Set.range (fun f : familyPow ℱ n ↦ dist (f.1 x) (f.1 x)) ⊆ {0} := by
      rintro _ ⟨f, rfl⟩; simp
    exact le_antisymm
      (csSup_le ⟨0, ⟨f₀, hf₀⟩, dist_self (f₀ x)⟩
        (fun r hr ↦ by simp [mem_singleton_iff.mp (hrange hr)]))
      (le_csSup ⟨0, fun r hr ↦ by simp [mem_singleton_iff.mp (hrange hr)]⟩
        ⟨⟨f₀, hf₀⟩, dist_self (f₀ x)⟩)
  · rw [jachymskiSupDist_eq_zero_of_empty ℱ n x x hne]

private theorem jachymskiSupDist_comm {X : Type*} [MetricSpace X]
    (ℱ : Set (X → X)) (n : ℕ) (x y : X) :
    jachymskiSupDist ℱ n x y = jachymskiSupDist ℱ n y x := by
  have hrange :
      Set.range (fun f : familyPow ℱ n ↦ dist (f.1 x) (f.1 y)) =
      Set.range (fun f : familyPow ℱ n ↦ dist (f.1 y) (f.1 x)) := by
    ext r; simp [dist_comm]
  rw [jachymskiSupDist, jachymskiSupDist, hrange]

private theorem jachymskiSupDist_triangle {X : Type*} [MetricSpace X]
    {ℱ : Set (X → X)} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hL : familyLipConst (familyPow ℱ n) ≤ ENNReal.ofReal B) (x y z : X) :
    jachymskiSupDist ℱ n x z ≤ jachymskiSupDist ℱ n x y + jachymskiSupDist ℱ n y z := by
  by_cases hne : (familyPow ℱ n).Nonempty
  · rcases hne with ⟨f₀, hf₀⟩
    refine csSup_le ⟨dist (f₀ x) (f₀ z), ⟨f₀, hf₀⟩, rfl⟩ ?_
    rintro _ ⟨f, rfl⟩
    exact (dist_triangle (f.1 x) (f.1 y) (f.1 z)).trans
      (add_le_add (dist_le_jachymskiSupDist hB hL f.2 x y) (dist_le_jachymskiSupDist hB hL f.2 y z))
  · rw [jachymskiSupDist_eq_zero_of_empty ℱ n x z hne]
    exact add_nonneg (jachymskiSupDist_nonneg hB hL x y) (jachymskiSupDist_nonneg hB hL y z)

private noncomputable def jachymskiDist {X : Type*} [MetricSpace X]
    (ℱ : Set (X → X)) (q : ℝ) (x y : X) : ℝ :=
  dist x y + ∑' n : ℕ, jachymskiSupDist ℱ (n + 1) x y / q ^ (n + 1)

private theorem jachymskiDist_triangle {X : Type*} [MetricSpace X]
    {ℱ : Set (X → X)} {r q M : ℝ} (hq_pos : 0 < q)
    (hsummable : ∀ x y : X, Summable fun n : ℕ ↦ jachymskiSupDist ℱ (n + 1) x y / q ^ (n + 1))
    (hL : ∀ n : ℕ, familyLipConst (familyPow ℱ (n + 1)) ≤ ENNReal.ofReal (M * r ^ (n + 1)))
    (hM_nonneg : ∀ n : ℕ, 0 ≤ M * r ^ (n + 1)) (x y z : X) :
    jachymskiDist ℱ q x z ≤ jachymskiDist ℱ q x y + jachymskiDist ℱ q y z := by
  simp only [jachymskiDist]
  have hterm : ∀ n : ℕ,
      jachymskiSupDist ℱ (n + 1) x z / q ^ (n + 1) ≤
        jachymskiSupDist ℱ (n + 1) x y / q ^ (n + 1) +
          jachymskiSupDist ℱ (n + 1) y z / q ^ (n + 1) := by
    intro n; rw [← add_div]
    exact div_le_div_of_nonneg_right
      (jachymskiSupDist_triangle (hM_nonneg n) (hL n) x y z) (pow_nonneg hq_pos.le _)
  have htsum :
      (∑' n : ℕ, jachymskiSupDist ℱ (n + 1) x z / q ^ (n + 1)) ≤
        (∑' n : ℕ, jachymskiSupDist ℱ (n + 1) x y / q ^ (n + 1)) +
          (∑' n : ℕ, jachymskiSupDist ℱ (n + 1) y z / q ^ (n + 1)) := by
    rw [← (hsummable x y).tsum_add (hsummable y z)]
    exact (hsummable x z).tsum_le_tsum hterm ((hsummable x y).add (hsummable y z))
  linarith [dist_triangle x y z]

@[instance_reducible]
private noncomputable def jachymskiMetric (X : Type*) [MetricSpace X]
    (ℱ : Set (X → X)) (q C : ℝ) (hC_ge_one : 1 ≤ C)
    (hdist_le : ∀ x y : X, dist x y ≤ jachymskiDist ℱ q x y)
    (hjdist_le : ∀ x y : X, jachymskiDist ℱ q x y ≤ C * dist x y)
    (htri : ∀ x y z : X, jachymskiDist ℱ q x z ≤ jachymskiDist ℱ q x y + jachymskiDist ℱ q y z) :
    MetricSpace X :=
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge_one
  MetricSpace.ofDistTopology (jachymskiDist ℱ q)
    (fun x ↦ by simp [jachymskiDist, jachymskiSupDist_self])
    (fun x y ↦ by simp only [jachymskiDist, dist_comm, jachymskiSupDist_comm])
    htri
    (fun s ↦ by
      rw [Metric.isOpen_iff]
      constructor
      · intro hs x hx
        rcases hs x hx with ⟨ε, hε, hball⟩
        refine ⟨ε / C, div_pos hε hC_pos, fun y hy ↦ hball ?_⟩
        rw [Metric.mem_ball]
        have hy' : jachymskiDist ℱ q y x < ε / C := by
          simpa only [jachymskiDist, dist_comm, jachymskiSupDist_comm] using hy
        exact (hdist_le y x).trans_lt (hy'.trans_le (div_le_self hε.le hC_ge_one))
      · intro hs x hx
        rcases hs x hx with ⟨ε, hε, hball⟩
        refine ⟨ε / C, div_pos hε hC_pos, fun y hy ↦ hball y ?_⟩
        rw [Metric.mem_ball, dist_comm] at hy
        calc jachymskiDist ℱ q x y
          _ ≤ C * dist x y := hjdist_le x y
          _ < C * (ε / C) := mul_lt_mul_of_pos_left hy hC_pos
          _ = ε := mul_div_cancel₀ ε hC_pos.ne')
    (fun {x y} h ↦ dist_eq_zero.mp (le_antisymm (h ▸ hdist_le x y) dist_nonneg))

private theorem dist_jachymskiMetric {X : Type*} [MetricSpace X]
    (ℱ : Set (X → X)) (q C : ℝ) (hC_ge_one : 1 ≤ C)
    (hdist_le : ∀ x y : X, dist x y ≤ jachymskiDist ℱ q x y)
    (hjdist_le : ∀ x y : X, jachymskiDist ℱ q x y ≤ C * dist x y)
    (htri : ∀ x y z : X, jachymskiDist ℱ q x z ≤ jachymskiDist ℱ q x y + jachymskiDist ℱ q y z)
    (x y : X) :
    @dist X (jachymskiMetric X ℱ q C hC_ge_one hdist_le hjdist_le htri).toDist x y =
      jachymskiDist ℱ q x y := by
  unfold jachymskiMetric; rfl

private theorem exists_geom_lip_bound {X : Type*} (m : MetricSpace X) (ℱ : Set (X → X))
    (hℱ : @familyLipConst X m ℱ < ⊤) (hr_lt : @genJointSpectralRadius X m ℱ < 1) :
    ∃ r q M : ℝ, 0 < r ∧ r < q ∧ q < 1 ∧ 0 < M ∧
      ∀ n : ℕ, @familyLipConst X m (familyPow ℱ (n + 1)) ≤ ENNReal.ofReal (M * r ^ (n + 1)) := by
  let _ : MetricSpace X := m
  rw [genJointSpectralRadius_eq_iInf hℱ, iInf_lt_iff] at hr_lt
  rcases hr_lt with ⟨N, hN⟩
  set α : ℝ := ((familyLipConst (familyPow ℱ (N + 1))) ^ ((1 : ℝ) / (N + 1))).toReal
  have hα_nonneg : 0 ≤ α := ENNReal.toReal_nonneg
  have hα_lt : α < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using hN)
  have hN_ne_top : ((familyLipConst (familyPow ℱ (N + 1))) ^ ((1 : ℝ) / (N + 1))) ≠ ⊤ :=
    (hN.trans ENNReal.one_lt_top).ne
  have hpowN : familyLipConst (familyPow ℱ (N + 1)) = ENNReal.ofReal (α ^ (N + 1)) := by
    have h1 : (familyLipConst (familyPow ℱ (N + 1))) ^ ((1 : ℝ) / (N + 1)) = ENNReal.ofReal α :=
      (ENNReal.ofReal_toReal hN_ne_top).symm
    have h2 : (((familyLipConst (familyPow ℱ (N + 1))) ^ ((1 : ℝ) / (N + 1))) ^ (N + 1)) =
        (ENNReal.ofReal α) ^ (N + 1) := congrArg (· ^ (N + 1)) h1
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_add, Nat.cast_one,
      one_div_mul_cancel (by positivity : (↑N + 1 : ℝ) ≠ 0),
      ENNReal.rpow_one, ← ENNReal.ofReal_pow hα_nonneg] at h2
    exact h2
  set r : ℝ := (α + 1) / 2
  set q : ℝ := (r + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt_q : r < q := by dsimp [q, r]; linarith
  have hq_lt_one : q < 1 := by dsimp [q, r]; linarith
  have hL_N : familyLipConst (familyPow ℱ (N + 1)) ≤ ENNReal.ofReal (r ^ (N + 1)) := by
    rw [hpowN]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hα_nonneg ?_ _)
    dsimp [r]; linarith
  set L₀ : ℝ := (familyLipConst ℱ).toReal
  set C₀ : ℝ := max 1 L₀
  have hC₀_ge_one : 1 ≤ C₀ := le_max_left 1 L₀
  have hL₀_le : familyLipConst ℱ ≤ ENNReal.ofReal C₀ := by
    rw [← ENNReal.ofReal_toReal hℱ.ne]; exact ENNReal.ofReal_le_ofReal (le_max_right 1 L₀)
  set M : ℝ := (r⁻¹) ^ (N + 1) * C₀ ^ (N + 1)
  refine ⟨r, q, M, hr_pos, hr_lt_q, hq_lt_one, by positivity, fun n ↦ ?_⟩
  set d : ℕ := (n + 1) / (N + 1)
  set rem : ℕ := (n + 1) % (N + 1)
  have hdecomp : n + 1 = d * (N + 1) + rem := div_add_mod_comm (n + 1) (N + 1)
  have hrem_le : rem ≤ N + 1 := (Nat.mod_lt (n + 1) (Nat.succ_pos N)).le
  have h1 : familyLipConst (familyPow ℱ (d * (N + 1))) ≤
      ENNReal.ofReal (r ^ (d * (N + 1))) := by
    calc familyLipConst (familyPow ℱ (d * (N + 1)))
      _ ≤ (familyLipConst (familyPow ℱ (N + 1))) ^ d := familyLipConst_familyPow_mul_le ℱ d (N + 1)
      _ ≤ (ENNReal.ofReal (r ^ (N + 1))) ^ d := pow_le_pow_left' hL_N d
      _ = ENNReal.ofReal ((r ^ (N + 1)) ^ d) :=
          (ENNReal.ofReal_pow (pow_nonneg hr_pos.le _) d).symm
      _ = ENNReal.ofReal (r ^ (d * (N + 1))) := by rw [← pow_mul, mul_comm]
  have h2 : familyLipConst (familyPow ℱ rem) ≤ ENNReal.ofReal (C₀ ^ (N + 1)) := by
    calc familyLipConst (familyPow ℱ rem)
      _ ≤ (familyLipConst ℱ) ^ rem := familyLipConst_familyPow_le_pow ℱ rem
      _ ≤ (ENNReal.ofReal C₀) ^ rem := pow_le_pow_left' hL₀_le rem
      _ = ENNReal.ofReal (C₀ ^ rem) := (ENNReal.ofReal_pow (zero_le_one.trans hC₀_ge_one) rem).symm
      _ ≤ ENNReal.ofReal (C₀ ^ (N + 1)) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hC₀_ge_one hrem_le)
  have hreal : r ^ (d * (N + 1)) * C₀ ^ (N + 1) ≤ M * r ^ (n + 1) := by
    have hr_inv_ge_one : 1 ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr (by linarith)
    have hpow_eq : r ^ (n + 1) = r ^ (d * (N + 1)) * r ^ rem := by rw [hdecomp, pow_add]
    have hcancel : r ^ (d * (N + 1)) = (r⁻¹) ^ rem * r ^ (n + 1) := by
      rw [hpow_eq, inv_pow, mul_comm (r ^ (d * (N + 1))) (r ^ rem), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hr_pos.ne'), one_mul]
    calc r ^ (d * (N + 1)) * C₀ ^ (N + 1)
      _ = ((r⁻¹) ^ rem * C₀ ^ (N + 1)) * r ^ (n + 1) := by rw [hcancel]; ring
      _ ≤ ((r⁻¹) ^ (N + 1) * C₀ ^ (N + 1)) * r ^ (n + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr_pos.le _)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr_inv_ge_one hrem_le)
            (pow_nonneg (zero_le_one.trans hC₀_ge_one) _)
  calc familyLipConst (familyPow ℱ (n + 1))
    _ = familyLipConst (familyPow ℱ (d * (N + 1) + rem)) := by simp only [hdecomp]
    _ ≤ familyLipConst (familyPow ℱ (d * (N + 1))) * familyLipConst (familyPow ℱ rem) :=
        familyLipConst_familyPow_add_le ℱ (d * (N + 1)) rem
    _ ≤ ENNReal.ofReal (r ^ (d * (N + 1))) * ENNReal.ofReal (C₀ ^ (N + 1)) := mul_le_mul' h1 h2
    _ = ENNReal.ofReal (r ^ (d * (N + 1)) * C₀ ^ (N + 1)) :=
        (ENNReal.ofReal_mul (pow_nonneg hr_pos.le _)).symm
    _ ≤ ENNReal.ofReal (M * r ^ (n + 1)) := ENNReal.ofReal_le_ofReal hreal

private theorem jachymski_forward {X : Type*} (m : MetricSpace X) (ℱ : Set (X → X))
    (hℱ : @familyLipConst X m ℱ < ⊤) (hr_lt : @genJointSpectralRadius X m ℱ < 1) :
    ∃ ρ : MetricSpace X, AreLipEquivMetrics ρ m ∧ @familyLipConst X ρ ℱ < 1 := by
  let _ : MetricSpace X := m
  obtain ⟨r, q, M, hr_pos, hr_lt_q, hq_lt_one, hM_pos, hL_bound⟩ :=
    exists_geom_lip_bound m ℱ hℱ hr_lt
  have hq_pos : 0 < q := hr_pos.trans hr_lt_q
  have hrq_nonneg : 0 ≤ r / q := div_nonneg hr_pos.le hq_pos.le
  have hgeom_sum : Summable (fun n : ℕ ↦ (r / q) ^ (n + 1)) := by
    simpa only [pow_succ'] using
      (summable_geometric_of_lt_one hrq_nonneg ((div_lt_one hq_pos).mpr hr_lt_q)).mul_left (r / q)
  have hterm_le : ∀ (n : ℕ) (x y : X),
      jachymskiSupDist ℱ (n + 1) x y / q ^ (n + 1) ≤ (M * dist x y) * (r / q) ^ (n + 1) := by
    intro n x y
    calc jachymskiSupDist ℱ (n + 1) x y / q ^ (n + 1)
      _ ≤ (M * r ^ (n + 1) * dist x y) / q ^ (n + 1) :=
          div_le_div_of_nonneg_right
            (jachymskiSupDist_le_of_lip (by positivity) (hL_bound n) x y) (pow_nonneg hq_pos.le _)
      _ = (M * dist x y) * (r / q) ^ (n + 1) := by rw [div_pow]; ring
  have hsummable : ∀ x y : X,
      Summable (fun n : ℕ ↦ jachymskiSupDist ℱ (n + 1) x y / q ^ (n + 1)) := fun x y ↦
    Summable.of_nonneg_of_le
      (fun n ↦ div_nonneg (jachymskiSupDist_nonneg (by positivity) (hL_bound n) x y)
        (pow_nonneg hq_pos.le _))
      (fun n ↦ hterm_le n x y) (hgeom_sum.mul_left (M * dist x y))
  set C : ℝ := 1 + M * ∑' n : ℕ, (r / q) ^ (n + 1)
  have hC_ge_one : 1 ≤ C := by
    have : 0 ≤ M * ∑' n : ℕ, (r / q) ^ (n + 1) :=
      mul_nonneg hM_pos.le (tsum_nonneg fun n ↦ pow_nonneg hrq_nonneg _)
    linarith
  have hdist_le : ∀ x y : X, dist x y ≤ jachymskiDist ℱ q x y := by
    intro x y; rw [jachymskiDist]
    have hnn : 0 ≤ ∑' n : ℕ, jachymskiSupDist ℱ (n + 1) x y / q ^ (n + 1) :=
      tsum_nonneg fun n ↦ div_nonneg
        (jachymskiSupDist_nonneg (by positivity) (hL_bound n) x y) (pow_nonneg hq_pos.le _)
    linarith
  have hjdist_le : ∀ x y : X, jachymskiDist ℱ q x y ≤ C * dist x y := by
    intro x y; rw [jachymskiDist]
    have htsum_le : (∑' n : ℕ, jachymskiSupDist ℱ (n + 1) x y / q ^ (n + 1)) ≤
        (M * dist x y) * ∑' n : ℕ, (r / q) ^ (n + 1) := by
      rw [← hgeom_sum.tsum_mul_left (M * dist x y)]
      exact (hsummable x y).tsum_le_tsum (fun n ↦ hterm_le n x y)
        (hgeom_sum.mul_left (M * dist x y))
    have : dist x y + (M * dist x y) * ∑' n : ℕ, (r / q) ^ (n + 1) = C * dist x y := by
      simp only [C]; ring
    linarith
  have htri := jachymskiDist_triangle hq_pos hsummable hL_bound (fun _ ↦ by positivity)
  refine ⟨jachymskiMetric X ℱ q C hC_ge_one hdist_le hjdist_le htri, ?_, ?_⟩
  · have hmρ :
        AreLipEquivMetrics m (jachymskiMetric X ℱ q C hC_ge_one hdist_le hjdist_le htri) := by
      rw [areLipEquivMetrics_def]
      refine ⟨1, C, zero_lt_one, zero_lt_one.trans_le hC_ge_one, fun x y ↦ ?_⟩
      rw [dist_jachymskiMetric, one_mul]; exact ⟨hdist_le x y, hjdist_le x y⟩
    exact hmρ.symm
  · have hcontr :
        @familyLipConst X (jachymskiMetric X ℱ q C hC_ge_one hdist_le hjdist_le htri) ℱ ≤
          ENNReal.ofReal q := by
      rw [@familyLipConst_le_ofReal_iff X
        (jachymskiMetric X ℱ q C hC_ge_one hdist_le hjdist_le htri) ℱ q hq_pos.le]
      intro g hg x y
      rw [dist_jachymskiMetric, dist_jachymskiMetric, jachymskiDist, jachymskiDist]
      have hg1 : g ∈ familyPow ℱ 1 := by rw [familyPow_one]; exact hg
      have h0 : dist (g x) (g y) ≤ q * (jachymskiSupDist ℱ 1 x y / q ^ 1) := by
        rw [pow_one, mul_div_cancel₀ _ hq_pos.ne']
        exact dist_le_jachymskiSupDist (by positivity) (hL_bound 0) hg1 x y
      have hstep : ∀ n : ℕ,
          jachymskiSupDist ℱ (n + 1) (g x) (g y) / q ^ (n + 1) ≤
            q * (jachymskiSupDist ℱ (n + 2) x y / q ^ (n + 2)) := by
        intro n
        have hsup : jachymskiSupDist ℱ (n + 1) (g x) (g y) ≤ jachymskiSupDist ℱ (n + 2) x y := by
          by_cases hne : (familyPow ℱ (n + 1)).Nonempty
          · rcases hne with ⟨f₀, hf₀⟩
            refine csSup_le ⟨dist (f₀ (g x)) (f₀ (g y)), ⟨f₀, hf₀⟩, rfl⟩ ?_
            rintro _ ⟨f, rfl⟩
            exact dist_le_jachymskiSupDist (by positivity) (hL_bound (n + 1))
              (comp_mem_familyPow_succ f.2 hg) x y
          · rw [jachymskiSupDist_eq_zero_of_empty ℱ (n + 1) (g x) (g y) hne]
            exact jachymskiSupDist_nonneg (by positivity) (hL_bound (n + 1)) x y
        rw [pow_succ' q (n + 1), ← mul_div_assoc, mul_div_mul_left _ _ hq_pos.ne']
        exact div_le_div_of_nonneg_right hsup (pow_nonneg hq_pos.le _)
      have htail :
          (∑' n : ℕ, jachymskiSupDist ℱ (n + 1) (g x) (g y) / q ^ (n + 1)) ≤
            q * ∑' n : ℕ, jachymskiSupDist ℱ (n + 2) x y / q ^ (n + 2) := by
        have hshift :
            q * ∑' n : ℕ, jachymskiSupDist ℱ (n + 2) x y / q ^ (n + 2) =
              ∑' n : ℕ, q * (jachymskiSupDist ℱ (n + 2) x y / q ^ (n + 2)) :=
          (((hsummable x y).comp_injective (add_left_injective 1)).tsum_mul_left q).symm
        rw [hshift]
        exact (hsummable (g x) (g y)).tsum_le_tsum hstep
          (((hsummable x y).comp_injective (add_left_injective 1)).mul_left q)
      have hsplit :
          (∑' n : ℕ, jachymskiSupDist ℱ (n + 1) x y / q ^ (n + 1)) =
            jachymskiSupDist ℱ 1 x y / q ^ 1 +
              ∑' n : ℕ, jachymskiSupDist ℱ (n + 2) x y / q ^ (n + 2) := by
        rw [← (hsummable x y).sum_add_tsum_nat_add 1, Finset.sum_range_one]
      have hd_nonneg : 0 ≤ dist x y := dist_nonneg
      nlinarith
    exact hcontr.trans_lt (ENNReal.ofReal_lt_one.mpr hq_lt_one)

private theorem jachymski_backward {X : Type*} (m : MetricSpace X) (ℱ : Set (X → X))
    {ρ : MetricSpace X} (hlip : AreLipEquivMetrics ρ m) (hcontr : @familyLipConst X ρ ℱ < 1) :
    @genJointSpectralRadius X m ℱ < 1 := by
  rcases (areLipEquivMetrics_def ρ m).mp hlip with ⟨c, C, hc, hC, hbound⟩
  set Lρ : ℝ := (@familyLipConst X ρ ℱ).toReal
  have hLρ_lt : Lρ < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using hcontr)
  set q : ℝ := (Lρ + 1) / 2
  have hq_pos : 0 < q := by dsimp [q]; linarith [ENNReal.toReal_nonneg (a := @familyLipConst X ρ ℱ)]
  have hq_lt_one : q < 1 := by dsimp [q]; linarith
  have hρ_le_q : @familyLipConst X ρ ℱ ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_toReal (hcontr.trans ENNReal.one_lt_top).ne]
    exact ENNReal.ofReal_le_ofReal (by dsimp [q]; linarith)
  set K : ℝ := C * c⁻¹
  have hK_pos : 0 < K := mul_pos hC (inv_pos.mpr hc)
  have hpow_bound : ∀ n : ℕ,
      (@familyLipConst X m (familyPow ℱ (n + 1))) ^ ((1 : ℝ) / (n + 1)) ≤
        ENNReal.ofReal (K ^ ((1 : ℝ) / (n + 1))) * ENNReal.ofReal q := by
    intro n
    have hρ_pow : @familyLipConst X ρ (familyPow ℱ (n + 1)) ≤ ENNReal.ofReal (q ^ (n + 1)) :=
      (@familyLipConst_familyPow_le_pow X ρ ℱ (n + 1)).trans
        ((pow_le_pow_left' hρ_le_q (n + 1)).trans_eq (ENNReal.ofReal_pow hq_pos.le (n + 1)).symm)
    have hm_pow : @familyLipConst X m (familyPow ℱ (n + 1)) ≤
        ENNReal.ofReal (K * q ^ (n + 1)) := by
      rw [@familyLipConst_le_ofReal_iff X m _ _ (mul_nonneg hK_pos.le (pow_nonneg hq_pos.le _))]
      intro f hf x y
      have h1 : @dist X ρ.toDist (f x) (f y) ≤ q ^ (n + 1) * @dist X ρ.toDist x y :=
        (@familyLipConst_le_ofReal_iff X ρ _ _ (pow_nonneg hq_pos.le _)).mp hρ_pow f hf x y
      have h2 : @dist X ρ.toDist x y ≤ c⁻¹ * @dist X m.toDist x y := by
        rw [le_inv_mul_iff₀ hc]; exact (hbound x y).1
      calc @dist X m.toDist (f x) (f y)
        _ ≤ C * @dist X ρ.toDist (f x) (f y) := (hbound (f x) (f y)).2
        _ ≤ C * (q ^ (n + 1) * (c⁻¹ * @dist X m.toDist x y)) :=
            mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hq_pos.le _))) hC.le
        _ = (K * q ^ (n + 1)) * @dist X m.toDist x y := by simp only [K]; ring
    have hp : (0 : ℝ) ≤ (1 : ℝ) / (n + 1) := by positivity
    calc (@familyLipConst X m (familyPow ℱ (n + 1))) ^ ((1 : ℝ) / (n + 1))
      _ ≤ (ENNReal.ofReal (K * q ^ (n + 1))) ^ ((1 : ℝ) / (n + 1)) :=
          ENNReal.rpow_le_rpow hm_pow hp
      _ = ENNReal.ofReal ((K * q ^ (n + 1)) ^ ((1 : ℝ) / (n + 1))) :=
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK_pos.le (pow_nonneg hq_pos.le _)) hp
      _ = ENNReal.ofReal (K ^ ((1 : ℝ) / (n + 1))) * ENNReal.ofReal q := by
          rw [Real.mul_rpow hK_pos.le (pow_nonneg hq_pos.le _),
            rpow_nat_add_one_one_div hq_pos.le n, ENNReal.ofReal_mul (Real.rpow_nonneg hK_pos.le _)]
  have hlim_rhs :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (K ^ ((1 : ℝ) / (n + 1))) * ENNReal.ofReal q)
        atTop (𝓝 (ENNReal.ofReal q)) := by
    have hK_tendsto : Tendsto (fun n : ℕ ↦ K ^ ((1 : ℝ) / (n + 1))) atTop (𝓝 1) := by
      simp_rw [Real.rpow_def_of_pos hK_pos]
      simpa only [Function.comp_def, mul_zero, Real.exp_zero] using
        (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul tendsto_one_div_nat_add_one)
    have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (K ^ ((1 : ℝ) / (n + 1)))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.ofReal_one] using
        (ENNReal.continuous_ofReal.tendsto 1).comp hK_tendsto
    have hmul := ENNReal.Tendsto.mul_const h1 (Or.inr (ENNReal.ofReal_ne_top (r := q)))
    simpa only [one_mul] using hmul
  set u : ℕ → ℝ≥0∞ :=
    fun n ↦ (@familyLipConst X m (familyPow ℱ (n + 1))) ^ ((1 : ℝ) / (n + 1))
  have hliminf_le : Filter.liminf u atTop ≤ ENNReal.ofReal q :=
    (Filter.liminf_le_limsup (f := atTop) (u := u)).trans
      ((Filter.limsup_le_limsup (Eventually.of_forall hpow_bound)).trans hlim_rhs.limsup_eq.le)
  rw [@genJointSpectralRadius_def X m]
  exact hliminf_le.trans_lt (ENNReal.ofReal_lt_one.mpr hq_lt_one)

/-- **Jachymski's Theorem (`\cite[Corollary 3.4]{JJ}`)**
(`main.tex`, lines 268–270):
for a metric space $(X, d)$ and a family $\mathcal{F}$ with $L_d(\mathcal{F}) < \infty$,
$r_d(\mathcal{F}) < 1$ if and only if there exists a Lipschitz equivalent metric $\rho$
on $X$ with $L_\rho(\mathcal{F}) < 1$. -/
theorem jachymski_corollary_3_4 {X : Type*} (m : MetricSpace X) (ℱ : Set (X → X))
    (hℱ : @familyLipConst X m ℱ < ⊤) :
    @genJointSpectralRadius X m ℱ < 1 ↔
      ∃ ρ : MetricSpace X, AreLipEquivMetrics ρ m ∧ @familyLipConst X ρ ℱ < 1 :=
  ⟨jachymski_forward m ℱ hℱ, fun ⟨_, hlip, hcontr⟩ ↦ jachymski_backward m ℱ hlip hcontr⟩

end JachymskiTheorem

section Remark46

variable {X : Type*} [MetricSpace X]

/-- With respect to `remetrizeMetric`, the $(n+1)$-th family iterate $\mathcal{F}^{n+1}$ has
Lipschitz constant at most $(1 + \varepsilon)^{n+1}$. -/
theorem familyLipConst_familyPow_remetrizeMetric_le (ℱ : Set (X → X)) (ε : ℝ) (hε : 0 < ε)
    (hℱ : ∀ n : ℕ, (familyPow ℱ (n + 1)).Equicontinuous) (n : ℕ) :
    @familyLipConst X (remetrizeMetric X ℱ ε hε hℱ) (familyPow ℱ (n + 1)) ≤
      ENNReal.ofReal ((1 + ε) ^ (n + 1)) := by
  have h1 : @familyLipConst X (remetrizeMetric X ℱ ε hε hℱ) ℱ ≤ ENNReal.ofReal (1 + ε) := by
    rw [@familyLipConst_def X (remetrizeMetric X ℱ ε hε hℱ)]
    exact iSup₂_le fun g hg ↦ lipConst_remetrizeMetric_le ℱ ε hε hℱ hg
  calc @familyLipConst X (remetrizeMetric X ℱ ε hε hℱ) (familyPow ℱ (n + 1))
    _ ≤ (@familyLipConst X (remetrizeMetric X ℱ ε hε hℱ) ℱ) ^ (n + 1) :=
        @familyLipConst_familyPow_le_pow X (remetrizeMetric X ℱ ε hε hℱ) ℱ (n + 1)
    _ ≤ (ENNReal.ofReal (1 + ε)) ^ (n + 1) := pow_le_pow_left' h1 (n + 1)
    _ = ENNReal.ofReal ((1 + ε) ^ (n + 1)) := (ENNReal.ofReal_pow (by linarith) (n + 1)).symm

/-- **Remark 4.6** (`main.tex`, lines 272–280):
with respect to the remetrization $\rho = \rho_{\mathcal{F},\varepsilon}$, the generalized joint
spectral radius satisfies $r_\rho(\mathcal{F}) \le 1 + \varepsilon$. -/
theorem genJointSpectralRadius_remetrizeMetric_le (ℱ : Set (X → X)) (ε : ℝ) (hε : 0 < ε)
    (hℱ : ∀ n : ℕ, (familyPow ℱ (n + 1)).Equicontinuous) :
    @genJointSpectralRadius X (remetrizeMetric X ℱ ε hε hℱ) ℱ ≤ ENNReal.ofReal (1 + ε) := by
  set u : ℕ → ℝ≥0∞ := fun n ↦
    (@familyLipConst X (remetrizeMetric X ℱ ε hε hℱ) (familyPow ℱ (n + 1))) ^
      ((1 : ℝ) / (n + 1))
  have hbound : ∀ n : ℕ, u n ≤ ENNReal.ofReal (1 + ε) := by
    intro n
    have hp : (0 : ℝ) ≤ (1 : ℝ) / (n + 1) := by positivity
    calc u n
      _ ≤ (ENNReal.ofReal ((1 + ε) ^ (n + 1))) ^ ((1 : ℝ) / (n + 1)) :=
          ENNReal.rpow_le_rpow (familyLipConst_familyPow_remetrizeMetric_le ℱ ε hε hℱ n) hp
      _ = ENNReal.ofReal (((1 + ε) ^ (n + 1)) ^ ((1 : ℝ) / (n + 1))) :=
          ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (by linarith) _) hp
      _ = ENNReal.ofReal (1 + ε) := by rw [rpow_nat_add_one_one_div (by linarith) n]
  rw [@genJointSpectralRadius_def X (remetrizeMetric X ℱ ε hε hℱ)]
  exact (Filter.liminf_le_limsup (f := atTop) (u := u)).trans
    ((Filter.limsup_le_limsup (Eventually.of_forall hbound)).trans
      (tendsto_const_nhds (x := ENNReal.ofReal (1 + ε))).limsup_eq.le)

end Remark46

end Papers.arxiv_2405_16977
