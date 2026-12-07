module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Némethi, Willem Veys, "Filtrations
   associated with singularities", arXiv:2405.10898, https://arxiv.org/abs/2405.10898. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.PiTopology

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Normal Form Expansion for the 3-Dimensional Quadric Hypersurface (Example 1.2)

This module formalizes the unique normal form expansion in $\mathbb{C}\llbracket x, y, z \rrbracket$
for Example 1.2 of Némethi and Veys on the $3$-dimensional quadric hypersurface
$(S, o) = \{xy - z^2 = 0\} \subset (\mathbb{C}^3, o)$, writing every formal power series uniquely as
$$f(x, y, z) = \sum_{i, j \ge 0,\; k \in \{0, 1\},\; l \ge 0} a_{i, j, k, l}\,
  x^i y^j z^k (x y - z^2)^l.$$

## Main declarations

* `Papers.«arxiv-2405.10898».varX`, `Papers.«arxiv-2405.10898».varY`,
  `Papers.«arxiv-2405.10898».varZ`, `Papers.«arxiv-2405.10898».quadricEq`,
  `Papers.«arxiv-2405.10898».quadricIdeal`: coordinate ring
  $\mathbb{C}\llbracket x, y, z \rrbracket$ of $(\mathbb{C}^3, o)$ and defining equation
  $h = xy - z^2$ of $(S, o)$.
* `Papers.«arxiv-2405.10898».normalBasisElem`, `Papers.«arxiv-2405.10898».normalBasisDeg`,
  `Papers.«arxiv-2405.10898».exp3`: basis elements $x^i y^j z^k (xy - z^2)^l$, their total degree
  $i + j + k + 2l$, and $3$-variable multi-exponents.
* `Papers.«arxiv-2405.10898».existsUnique_normalForm`, `Papers.«arxiv-2405.10898».normalCoeff`,
  `Papers.«arxiv-2405.10898».normalCoeff_quadricEq_mul`: existence and uniqueness of the normal form
  expansion and the shift law under multiplication by $xy - z^2$.

## Source correspondence

* `main.tex` (`arXiv:2405.10898`, Section 4,
  Example 1.2, lines 898–906): `varX`, `varY`, `varZ`, `quadricEq`, `quadricIdeal`,
  `normalBasisElem`, `existsUnique_normalForm`, `normalCoeff`, `normalCoeff_quadricEq_mul`.
-/

public section

open scoped MvPowerSeries.WithPiTopology BigOperators

namespace Papers.arxiv_2405_10898

/-! ### 4.2.1 Ambient Space $(\mathbb{C}^3, o)$ and Quadric Hypersurface $(S, o)$ -/

/-- Coordinate variable $x$ in $\mathbb{C}\llbracket x, y, z \rrbracket$. -/
@[expose]
noncomputable def varX : MvPowerSeries (Fin 3) ℂ := MvPowerSeries.X 0

/-- Coordinate variable $y$ in $\mathbb{C}\llbracket x, y, z \rrbracket$. -/
@[expose]
noncomputable def varY : MvPowerSeries (Fin 3) ℂ := MvPowerSeries.X 1

/-- Coordinate variable $z$ in $\mathbb{C}\llbracket x, y, z \rrbracket$. -/
@[expose]
noncomputable def varZ : MvPowerSeries (Fin 3) ℂ := MvPowerSeries.X 2

/-- Defining equation $h = xy - z^2$ of the quadric hypersurface $(S, o) \subset (\mathbb{C}^3, o)$
(`arXiv:2405.10898`, Example 1.2). -/
noncomputable def quadricEq : MvPowerSeries (Fin 3) ℂ := varX * varY - varZ ^ 2

theorem quadricEq_def : quadricEq = varX * varY - varZ ^ 2 := by rfl

/-- Defining ideal $(xy - z^2) \subset \mathbb{C}\llbracket x, y, z \rrbracket$ of $(S, o)$. -/
@[expose]
noncomputable def quadricIdeal : Ideal (MvPowerSeries (Fin 3) ℂ) := Ideal.span {quadricEq}

/-- Normal form basis element $x^i y^j z^k (xy - z^2)^l$ for
$(i, j, k, l) \in \mathbb{N} \times \mathbb{N} \times \mathrm{Fin}\,2 \times \mathbb{N}$. -/
noncomputable def normalBasisElem (idx : ℕ × ℕ × Fin 2 × ℕ) : MvPowerSeries (Fin 3) ℂ :=
  varX ^ idx.1 * varY ^ idx.2.1 * varZ ^ (idx.2.2.1 : ℕ) * quadricEq ^ idx.2.2.2

theorem normalBasisElem_def (idx : ℕ × ℕ × Fin 2 × ℕ) :
    normalBasisElem idx =
      varX ^ idx.1 * varY ^ idx.2.1 * varZ ^ (idx.2.2.1 : ℕ) * quadricEq ^ idx.2.2.2 := by
  rfl

/-- Total homogeneous degree $i + j + k + 2l$ of $x^i y^j z^k (xy - z^2)^l$. -/
def normalBasisDeg (idx : ℕ × ℕ × Fin 2 × ℕ) : ℕ :=
  idx.1 + idx.2.1 + (idx.2.2.1 : ℕ) + 2 * idx.2.2.2

theorem normalBasisDeg_def (idx : ℕ × ℕ × Fin 2 × ℕ) :
    normalBasisDeg idx = idx.1 + idx.2.1 + (idx.2.2.1 : ℕ) + 2 * idx.2.2.2 := by
  rfl

/-- Exponent vector $(a, b, c) \in (\mathrm{Fin}\,3 \to_0 \mathbb{N})$ for a triple `(a, b, c)`. -/
noncomputable def exp3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

theorem exp3_def (a b c : ℕ) :
    exp3 a b c = Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c := by
  rfl

@[simp] lemma exp3_apply_zero (a b c : ℕ) : exp3 a b c 0 = a := by simp [exp3]
@[simp] lemma exp3_apply_one (a b c : ℕ) : exp3 a b c 1 = b := by simp [exp3]
@[simp] lemma exp3_apply_two (a b c : ℕ) : exp3 a b c 2 = c := by simp [exp3]

lemma exp3_ext (e : Fin 3 →₀ ℕ) : e = exp3 (e 0) (e 1) (e 2) := by
  ext i; fin_cases i <;> simp

lemma degree_exp3 (a b c : ℕ) : (exp3 a b c).degree = a + b + c := by
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _), Fin.sum_univ_three]
  · simp [add_assoc]
  · simp

@[simp] lemma weight_u_apply (e : Fin 3 →₀ ℕ) : Finsupp.weight ![1, 0, 0] e = e 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_subset (Finset.subset_univ _),
    Fin.sum_univ_three]
  · simp
  · intro x _ hx; rw [Finsupp.notMem_support_iff.mp hx, zero_smul]

lemma varX_pow_mul_varY_pow_mul_varZ_pow (a b c : ℕ) :
    varX ^ a * varY ^ b * varZ ^ c = MvPowerSeries.monomial (exp3 a b c) 1 := by
  have hX : (varX ^ a : MvPowerSeries (Fin 3) ℂ) =
      MvPowerSeries.monomial (Finsupp.single 0 a) 1 := by simp [varX, MvPowerSeries.X_pow_eq]
  have hY : (varY ^ b : MvPowerSeries (Fin 3) ℂ) =
      MvPowerSeries.monomial (Finsupp.single 1 b) 1 := by simp [varY, MvPowerSeries.X_pow_eq]
  have hZ : (varZ ^ c : MvPowerSeries (Fin 3) ℂ) =
      MvPowerSeries.monomial (Finsupp.single 2 c) 1 := by simp [varZ, MvPowerSeries.X_pow_eq]
  rw [hX, hY, hZ, MvPowerSeries.monomial_mul_monomial, MvPowerSeries.monomial_mul_monomial,
    one_mul, one_mul, exp3]

/-- Explicit expansion of $x^i y^j z^k (xy - z^2)^l$ into monomials via the binomial theorem. -/
lemma normalBasisElem_eq_sum (i j l : ℕ) (k : Fin 2) :
    normalBasisElem (i, j, k, l) =
      ∑ r ∈ Finset.range (l + 1),
        ((Nat.choose l r : ℂ) * (-1 : ℂ) ^ (l - r)) •
          MvPowerSeries.monomial (exp3 (i + r) (j + r) ((k : ℕ) + 2 * (l - r))) 1 := by
  dsimp only [normalBasisElem]
  rw [quadricEq, sub_eq_add_neg, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_pow, neg_pow, ← pow_mul, Algebra.smul_def, map_mul, map_natCast, map_pow, map_neg,
    map_one, ← varX_pow_mul_varY_pow_mul_varZ_pow]
  ring

/-- Coefficient formula for `normalBasisElem (i, j, k, l)` at an exponent `e : Fin 3 →₀ ℕ`. -/
lemma coeff_normalBasisElem (i j l : ℕ) (k : Fin 2) (e : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff e (normalBasisElem (i, j, k, l)) =
      ∑ r ∈ Finset.range (l + 1),
        if exp3 (i + r) (j + r) ((k : ℕ) + 2 * (l - r)) = e then
          (Nat.choose l r : ℂ) * (-1 : ℂ) ^ (l - r)
        else 0 := by
  rw [normalBasisElem_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial]
  by_cases he : exp3 (i + r) (j + r) ((k : ℕ) + 2 * (l - r)) = e
  · simp [he]
  · simp [he, Ne.symm he]

/-- Homogeneity of `normalBasisElem`: every nonzero monomial coefficient has total degree
$i + j + k + 2l$. -/
lemma coeff_normalBasisElem_ne_zero_imp (idx : ℕ × ℕ × Fin 2 × ℕ) (e : Fin 3 →₀ ℕ)
    (h : MvPowerSeries.coeff e (normalBasisElem idx) ≠ 0) :
    e.degree = normalBasisDeg idx ∧ e 2 ≤ (idx.2.2.1 : ℕ) + 2 * idx.2.2.2 := by
  rcases idx with ⟨i, j, k, l⟩
  rw [coeff_normalBasisElem] at h
  obtain ⟨r, hr_mem, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [Finset.mem_range] at hr_mem
  split_ifs at hr with heq
  · subst heq
    refine ⟨?_, ?_⟩
    · simp only [degree_exp3, normalBasisDeg]; omega
    · simp only [exp3_apply_two]; omega
  · exact absurd rfl hr

/-- At the leading $z$-exponent $(i, j, k + 2l)$, the coefficient of $x^i y^j z^k (xy - z^2)^l$ is
$(-1)^l \ne 0$. -/
lemma coeff_normalBasisElem_leading (i j l : ℕ) (k : Fin 2) :
    MvPowerSeries.coeff (exp3 i j ((k : ℕ) + 2 * l)) (normalBasisElem (i, j, k, l)) =
      (-1 : ℂ) ^ l := by
  rw [coeff_normalBasisElem, Finset.sum_eq_single 0]
  · simp
  · intro r _ hr0
    rw [ite_eq_right_iff]
    intro heq
    have h0 := DFunLike.congr_fun heq 0
    simp only [exp3_apply_zero] at h0; omega
  · intro h0; simp at h0

lemma quadricEq_ne_zero : quadricEq ≠ 0 := by
  intro h0
  have hc := congr_arg (MvPowerSeries.coeff (exp3 1 1 0)) h0
  have h1 : MvPowerSeries.coeff (exp3 1 1 0) quadricEq = 1 := by
    have hq : quadricEq = normalBasisElem (0, 0, ⟨0, by decide⟩, 1) := by simp [normalBasisElem]
    rw [hq, coeff_normalBasisElem, Finset.sum_eq_single 1]
    · simp
    · intro r hr hr1
      simp only [Finset.mem_range] at hr
      rw [ite_eq_right_iff]
      intro heq
      have h0' := DFunLike.congr_fun heq 0
      simp only [exp3_apply_zero, zero_add] at h0'; omega
    · intro hmem; simp at hmem
  rw [h1, map_zero] at hc
  exact one_ne_zero hc

/-! ### 4.2.2 Unique Normal Form Expansion (`lines 905–906`) -/

/-- Finite subtype of normal form indices `(i, j, k, l)` of fixed total degree `d`. -/
abbrev NormalIndexDeg (d : ℕ) : Type :=
  { idx : ℕ × ℕ × Fin 2 × ℕ // normalBasisDeg idx = d }

/-- Finite subtype of 3-variable exponent vectors of fixed total degree `d`. -/
abbrev MonomIndexDeg (d : ℕ) : Type :=
  { e : Fin 3 →₀ ℕ // e.degree = d }

noncomputable instance instFintypeMonomIndexDeg (d : ℕ) : Fintype (MonomIndexDeg d) :=
  @Fintype.ofFinite _ <| Finite.of_injective
    (fun e : MonomIndexDeg d ↦
      ((⟨e.1 0, Nat.lt_succ_of_le (by have h := e.2; rw [exp3_ext e.1, degree_exp3] at h; omega)⟩,
        ⟨e.1 1, Nat.lt_succ_of_le (by have h := e.2; rw [exp3_ext e.1, degree_exp3] at h; omega)⟩,
        ⟨e.1 2, Nat.lt_succ_of_le (by have h := e.2; rw [exp3_ext e.1, degree_exp3] at h; omega)⟩) :
          Fin (d + 1) × Fin (d + 1) × Fin (d + 1)))
    (fun a b h ↦ by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2])

/-- Explicit bijection between `NormalIndexDeg d` and `MonomIndexDeg d` sending
$(i, j, k, l) \mapsto (i, j, k + 2l)$. -/
noncomputable def normalIndexDegEquivMonom (d : ℕ) : NormalIndexDeg d ≃ MonomIndexDeg d where
  toFun idx :=
    ⟨exp3 idx.1.1 idx.1.2.1 ((idx.1.2.2.1 : ℕ) + 2 * idx.1.2.2.2), by
      have hd := idx.2; simp only [normalBasisDeg] at hd; rw [degree_exp3]; omega⟩
  invFun e :=
    ⟨(e.1 0, e.1 1, ⟨e.1 2 % 2, Nat.mod_lt _ (by decide)⟩, e.1 2 / 2), by
      have hd := e.2; rw [exp3_ext e.1, degree_exp3] at hd; simp only [normalBasisDeg]; omega⟩
  left_inv := fun ⟨⟨i, j, ⟨k, hk⟩, l⟩, hd⟩ ↦ by
    apply Subtype.ext; dsimp
    exact Prod.ext (by simp)
      (Prod.ext (by simp) (Prod.ext (Fin.ext (by simp; omega)) (by simp; omega)))
  right_inv e := by
    rcases e with ⟨e, hd⟩
    ext i; fin_cases i <;> simp; omega

noncomputable instance instFintypeNormalIndexDeg (d : ℕ) : Fintype (NormalIndexDeg d) :=
  Fintype.ofEquiv (MonomIndexDeg d) (normalIndexDegEquivMonom d).symm

/-- Linear independence of `normalBasisElem` within each fixed total degree `d`. -/
lemma linearIndependent_normalBasisDeg (d : ℕ) :
    LinearIndependent ℂ (fun idx : NormalIndexDeg d ↦ normalBasisElem idx.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcoeff0 : ∀ (i j l i' j' l' : ℕ) (k k' : Fin 2), l' ≤ l →
      (i', j', k', l') ≠ (i, j, k, l) →
      MvPowerSeries.coeff (exp3 i j ((k : ℕ) + 2 * l)) (normalBasisElem (i', j', k', l')) = 0 := by
    intro i j l i' j' l' k k' hl_le hne
    by_contra hnz
    obtain ⟨_, hle⟩ := coeff_normalBasisElem_ne_zero_imp (i', j', k', l') _ hnz
    simp only [exp3_apply_two] at hle
    have hl' : l' = l := by omega
    subst hl'
    rw [coeff_normalBasisElem] at hnz
    obtain ⟨r, hr_mem, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    simp only [Finset.mem_range] at hr_mem
    split_ifs at hr with heq
    · have h0 := DFunLike.congr_fun heq 0
      have h1 := DFunLike.congr_fun heq 1
      have h2 := DFunLike.congr_fun heq 2
      simp only [exp3_apply_zero, exp3_apply_one, exp3_apply_two] at h0 h1 h2
      have hk2 := k.isLt; have hk'2 := k'.isLt
      have hr0 : r = 0 := by omega
      subst hr0
      have hi' : i' = i := by omega
      have hj' : j' = j := by omega
      have hk' : k' = k := Fin.ext (by omega)
      subst hi' hj' hk'; exact hne rfl
    · exact absurd rfl hr
  suffices h : ∀ (m i j l : ℕ) (k : Fin 2) (hd : normalBasisDeg (i, j, k, l) = d),
      d - 2 * l ≤ m → c ⟨(i, j, k, l), hd⟩ = 0 from
    fun ⟨⟨i, j, k, l⟩, hd⟩ ↦ h (d - 2 * l) i j l k hd le_rfl
  intro m
  induction m with
  | zero =>
    intro i j l k hd hm
    have hcoeff := congr_arg (MvPowerSeries.coeff (exp3 i j ((k : ℕ) + 2 * l))) hc
    rw [map_sum, map_zero, Finset.sum_eq_single ⟨(i, j, k, l), hd⟩] at hcoeff
    · rw [MvPowerSeries.coeff_smul, coeff_normalBasisElem_leading] at hcoeff
      exact (mul_eq_zero.mp hcoeff).resolve_right (pow_ne_zero l (by norm_num))
    · intro idx' _ hne
      rcases idx' with ⟨⟨i', j', k', l'⟩, hd'⟩
      simp only [normalBasisDeg] at hd hd'
      rw [MvPowerSeries.coeff_smul,
        hcoeff0 i j l i' j' l' k k' (by omega) (fun h ↦ hne (Subtype.ext h)), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | succ m ih =>
    intro i j l k hd hm
    have hcoeff := congr_arg (MvPowerSeries.coeff (exp3 i j ((k : ℕ) + 2 * l))) hc
    rw [map_sum, map_zero, Finset.sum_eq_single ⟨(i, j, k, l), hd⟩] at hcoeff
    · rw [MvPowerSeries.coeff_smul, coeff_normalBasisElem_leading] at hcoeff
      exact (mul_eq_zero.mp hcoeff).resolve_right (pow_ne_zero l (by norm_num))
    · intro idx' _ hne
      rw [MvPowerSeries.coeff_smul]
      rcases idx' with ⟨⟨i', j', k', l'⟩, hd'⟩
      simp only [normalBasisDeg] at hd hd'
      by_cases hl_gt : l < l'
      · rw [ih i' j' l' k' hd' (by omega), zero_mul]
      · rw [hcoeff0 i j l i' j' l' k k' (by omega) (fun h ↦ hne (Subtype.ext h)), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Every homogeneous component of degree `d` of `f` decomposes uniquely as a linear combination of
`normalBasisElem idx` for `idx : NormalIndexDeg d`. -/
lemma existsUnique_normalCoeff_deg (f : MvPowerSeries (Fin 3) ℂ) (d : ℕ) :
    ∃! c : NormalIndexDeg d → ℂ,
      ∀ e : Fin 3 →₀ ℕ, e.degree = d →
        (∑ idx : NormalIndexDeg d, c idx * MvPowerSeries.coeff e (normalBasisElem idx.1)) =
          MvPowerSeries.coeff e f := by
  let Φ : (NormalIndexDeg d → ℂ) →ₗ[ℂ] (MonomIndexDeg d → ℂ) :=
    { toFun := fun c e ↦ ∑ idx : NormalIndexDeg d,
        c idx * MvPowerSeries.coeff e.1 (normalBasisElem idx.1)
      map_add' := fun c₁ c₂ ↦ by ext e; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by ext e; simp [mul_assoc, Finset.mul_sum] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum : (∑ idx : NormalIndexDeg d, c idx • normalBasisElem idx.1) = 0 := by
      ext e; rw [map_sum, map_zero]
      by_cases hed : e.degree = d
      · simpa [Φ, MvPowerSeries.coeff_smul] using congr_fun hc ⟨e, hed⟩
      · refine Finset.sum_eq_zero fun idx _ ↦ ?_
        rw [MvPowerSeries.coeff_smul]
        suffices MvPowerSeries.coeff e (normalBasisElem idx.1) = 0 by rw [this, mul_zero]
        by_contra hnz
        exact hed ((coeff_normalBasisElem_ne_zero_imp idx.1 e hnz).1.trans idx.2)
    exact funext (Fintype.linearIndependent_iff.mp (linearIndependent_normalBasisDeg d) c hsum)
  have hcard : Module.finrank ℂ (NormalIndexDeg d → ℂ) =
      Module.finrank ℂ (MonomIndexDeg d → ℂ) := by
    rw [Module.finrank_pi, Module.finrank_pi]
    simp [Fintype.card_congr (normalIndexDegEquivMonom d)]
  have htop : LinearMap.range Φ = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hinj).trans hcard)
  have hbij : Function.Bijective Φ := ⟨hinj, LinearMap.range_eq_top.mp htop⟩
  obtain ⟨c, hc, huniq⟩ := hbij.existsUnique (fun e : MonomIndexDeg d ↦ MvPowerSeries.coeff e.1 f)
  refine ⟨c, fun e hed ↦ congr_fun hc ⟨e, hed⟩, fun c' hc' ↦ huniq c' (funext fun e ↦ hc' e.1 e.2)⟩

lemma finite_normalIndex_of_deg (d : ℕ) :
    { idx : ℕ × ℕ × Fin 2 × ℕ | normalBasisDeg idx = d }.Finite := by
  have : Finite { idx : ℕ × ℕ × Fin 2 × ℕ | normalBasisDeg idx = d } :=
    Finite.of_equiv (NormalIndexDeg d) (Equiv.refl _)
  exact Set.toFinite _

private lemma hasSum_coeff_normalForm_deg
    (a : ℕ × ℕ × Fin 2 × ℕ → ℂ) (e : Fin 3 →₀ ℕ) :
    HasSum (fun idx ↦ MvPowerSeries.coeff e (a idx • normalBasisElem idx))
      (∑ idx : NormalIndexDeg e.degree,
        a idx.1 * MvPowerSeries.coeff e (normalBasisElem idx.1)) := by
  have hfin := finite_normalIndex_of_deg e.degree
  have hsupp : ∀ idx ∉ hfin.toFinset,
      MvPowerSeries.coeff e (a idx • normalBasisElem idx) = 0 := by
    intro idx hmem; rw [MvPowerSeries.coeff_smul]
    suffices MvPowerSeries.coeff e (normalBasisElem idx) = 0 by rw [this, mul_zero]
    by_contra hnz; apply hmem; rw [Set.Finite.mem_toFinset]
    exact (coeff_normalBasisElem_ne_zero_imp idx e hnz).1.symm
  have hsum_eq :
      (∑ idx ∈ hfin.toFinset, MvPowerSeries.coeff e (a idx • normalBasisElem idx)) =
      ∑ idx : NormalIndexDeg e.degree,
        a idx.1 * MvPowerSeries.coeff e (normalBasisElem idx.1) := by
    refine Finset.sum_bij (fun idx hmem ↦ (⟨idx, (Set.Finite.mem_toFinset hfin).mp hmem⟩ :
        NormalIndexDeg e.degree)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact Subtype.mk.inj h
    · intro ⟨idx, hd⟩ _; exact ⟨idx, (Set.Finite.mem_toFinset hfin).mpr hd, rfl⟩
    · intro idx _; simp
  rw [← hsum_eq]
  exact hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) hsupp

/-- Any family of normal form coefficients `a : ℕ × ℕ × Fin 2 × ℕ → ℂ` is summable in
$\mathbb{C}\llbracket x, y, z \rrbracket$ with the coefficientwise topology. -/
theorem normalForm_summable (a : ℕ × ℕ × Fin 2 × ℕ → ℂ) :
    Summable (fun idx ↦ a idx • normalBasisElem idx) := by
  rw [MvPowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro e; exact (hasSum_coeff_normalForm_deg a e).summable

/-- **Unique normal form expansion** (`arXiv:2405.10898`, Example 1.2, lines 905–906):
every formal power series $f \in \mathbb{C}\llbracket x, y, z \rrbracket$ admits a unique
coefficient family
$a : \mathbb{N} \times \mathbb{N} \times \mathrm{Fin}\,2 \times \mathbb{N} \to \mathbb{C}$
such that $f = \sum_{i, j, k, l} a(i, j, k, l)\, x^i y^j z^k (x y - z^2)^l$. -/
theorem existsUnique_normalForm (f : MvPowerSeries (Fin 3) ℂ) :
    ∃! a : ℕ × ℕ × Fin 2 × ℕ → ℂ,
      HasSum (fun idx ↦ a idx • normalBasisElem idx) f := by
  let a₀ : ℕ × ℕ × Fin 2 × ℕ → ℂ := fun idx ↦
    (existsUnique_normalCoeff_deg f (normalBasisDeg idx)).choose ⟨idx, rfl⟩
  refine ⟨a₀, ?_, ?_⟩
  · dsimp only
    rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro e
    have hs := hasSum_coeff_normalForm_deg a₀ e
    have hcongr : (∑ idx : NormalIndexDeg e.degree,
        a₀ idx.1 * MvPowerSeries.coeff e (normalBasisElem idx.1)) =
        ∑ idx : NormalIndexDeg e.degree,
          (existsUnique_normalCoeff_deg f e.degree).choose idx *
            MvPowerSeries.coeff e (normalBasisElem idx.1) := by
      refine Finset.sum_congr rfl fun ⟨idx, hd⟩ _ ↦ ?_
      congr 1; simp only [a₀]
      have hcast : ∀ (d₁ d₂ : ℕ) (h1 : normalBasisDeg idx = d₁) (h2 : normalBasisDeg idx = d₂),
          d₁ = d₂ → (existsUnique_normalCoeff_deg f d₁).choose ⟨idx, h1⟩ =
            (existsUnique_normalCoeff_deg f d₂).choose ⟨idx, h2⟩ := by
        rintro d₁ d₂ h1 h2 rfl; rfl
      exact hcast _ _ rfl hd hd
    rwa [hcongr, (existsUnique_normalCoeff_deg f e.degree).choose_spec.1 e rfl] at hs
  · intro a ha; ext idx
    set d := normalBasisDeg idx
    have ha_deg : ∀ e : Fin 3 →₀ ℕ, e.degree = d →
        (∑ idx' : NormalIndexDeg d,
          a idx'.1 * MvPowerSeries.coeff e (normalBasisElem idx'.1)) =
          MvPowerSeries.coeff e f := by
      intro e hed
      have he := (MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mp ha) e
      have hcast : ∀ (d₁ d₂ : ℕ), e.degree = d₁ → d₁ = d₂ →
          HasSum (fun idx ↦ MvPowerSeries.coeff e (a idx • normalBasisElem idx))
            (∑ idx' : NormalIndexDeg d₂,
              a idx'.1 * MvPowerSeries.coeff e (normalBasisElem idx'.1)) := by
        rintro d₁ d₂ rfl rfl; exact hasSum_coeff_normalForm_deg a e
      exact (hcast _ _ rfl hed).unique he
    have huniq := (existsUnique_normalCoeff_deg f d).choose_spec.2
      (fun idx' : NormalIndexDeg d ↦ a idx'.1) ha_deg
    simpa [a₀, d] using congr_fun huniq ⟨idx, rfl⟩

/-- The unique normal form coefficient $a(i, j, k, l)$ of
$f \in \mathbb{C}\llbracket x, y, z \rrbracket$ in the expansion
$f = \sum_{i, j, k, l} a(i, j, k, l)\, x^i y^j z^k (x y - z^2)^l$. -/
noncomputable def normalCoeff (f : MvPowerSeries (Fin 3) ℂ) : ℕ × ℕ × Fin 2 × ℕ → ℂ :=
  (existsUnique_normalForm f).choose

lemma hasSum_normalCoeff (f : MvPowerSeries (Fin 3) ℂ) :
    HasSum (fun idx ↦ normalCoeff f idx • normalBasisElem idx) f :=
  (existsUnique_normalForm f).choose_spec.1

lemma normalCoeff_unique (f : MvPowerSeries (Fin 3) ℂ) (a : ℕ × ℕ × Fin 2 × ℕ → ℂ)
    (ha : HasSum (fun idx ↦ a idx • normalBasisElem idx) f) :
    a = normalCoeff f :=
  (existsUnique_normalForm f).choose_spec.2 a ha

@[simp] lemma normalCoeff_zero (idx : ℕ × ℕ × Fin 2 × ℕ) : normalCoeff 0 idx = 0 :=
  congr_fun (normalCoeff_unique (0 : MvPowerSeries (Fin 3) ℂ) 0 (by simp)).symm idx

lemma normalCoeff_add (f g : MvPowerSeries (Fin 3) ℂ) (idx : ℕ × ℕ × Fin 2 × ℕ) :
    normalCoeff (f + g) idx = normalCoeff f idx + normalCoeff g idx := by
  have h := normalCoeff_unique (f + g) (normalCoeff f + normalCoeff g) (by
    simpa [add_smul] using (hasSum_normalCoeff f).add (hasSum_normalCoeff g))
  exact congr_fun h.symm idx

lemma normalCoeff_sub (f g : MvPowerSeries (Fin 3) ℂ) (idx : ℕ × ℕ × Fin 2 × ℕ) :
    normalCoeff (f - g) idx = normalCoeff f idx - normalCoeff g idx := by
  have h := normalCoeff_unique (f - g) (normalCoeff f - normalCoeff g) (by
    simpa [sub_smul] using (hasSum_normalCoeff f).sub (hasSum_normalCoeff g))
  exact congr_fun h.symm idx

lemma normalCoeff_smul (c : ℂ) (f : MvPowerSeries (Fin 3) ℂ) (idx : ℕ × ℕ × Fin 2 × ℕ) :
    normalCoeff (c • f) idx = c * normalCoeff f idx := by
  have h := normalCoeff_unique (c • f) (fun i ↦ c * normalCoeff f i) (by
    simpa [smul_smul] using (hasSum_normalCoeff f).const_smul c)
  exact congr_fun h.symm idx

lemma normalCoeff_normalBasisElem (idx₀ idx : ℕ × ℕ × Fin 2 × ℕ)
    [DecidableEq (ℕ × ℕ × Fin 2 × ℕ)] :
    normalCoeff (normalBasisElem idx₀) idx = if idx = idx₀ then 1 else 0 := by
  have h := normalCoeff_unique (normalBasisElem idx₀) (fun i ↦ if i = idx₀ then 1 else 0) (by
    convert hasSum_single idx₀
      (f := fun i : ℕ × ℕ × Fin 2 × ℕ ↦ (if i = idx₀ then (1 : ℂ) else 0) • normalBasisElem i)
      (fun i hi ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), zero_smul]) using 1
    simp)
  simpa using congr_fun h.symm idx

/-- Effect of multiplication by $xy - z^2$ on normal form coefficients: it shifts $l \mapsto l + 1$
and sets the $l = 0$ layer to zero. -/
lemma normalCoeff_quadricEq_mul (q : MvPowerSeries (Fin 3) ℂ) (i j l : ℕ) (k : Fin 2) :
    normalCoeff (quadricEq * q) (i, j, k, l) =
      if l = 0 then 0 else normalCoeff q (i, j, k, l - 1) := by
  have hsum_q : HasSum (fun idx : ℕ × ℕ × Fin 2 × ℕ ↦
      normalCoeff q idx • normalBasisElem (idx.1, idx.2.1, idx.2.2.1, idx.2.2.2 + 1))
      (quadricEq * q) := by
    convert (hasSum_normalCoeff q).mul_left quadricEq using 1
    ext ⟨i', j', k', l'⟩; rw [mul_smul_comm]; congr 1
    dsimp [normalBasisElem]; rw [pow_succ']; ac_rfl
  let a' : ℕ × ℕ × Fin 2 × ℕ → ℂ := fun idx ↦
    if idx.2.2.2 = 0 then 0 else normalCoeff q (idx.1, idx.2.1, idx.2.2.1, idx.2.2.2 - 1)
  have hsum_a' : HasSum (fun idx ↦ a' idx • normalBasisElem idx) (quadricEq * q) := by
    have hinj : Function.Injective (fun idx : ℕ × ℕ × Fin 2 × ℕ ↦
        (idx.1, idx.2.1, idx.2.2.1, idx.2.2.2 + 1)) := by
      rintro ⟨i₁, j₁, k₁, l₁⟩ ⟨i₂, j₂, k₂, l₂⟩ h
      injection h with h1 h2; injection h2 with h2' h3; injection h3 with h3' h4
      subst h1 h2' h3'; cases Nat.succ.inj h4; rfl
    rw [← Function.Injective.hasSum_iff hinj]
    · convert hsum_q using 1; ext idx; simp [a']
    · intro idx hnot; dsimp [a']
      by_cases hl0 : idx.2.2.2 = 0
      · simp [hl0]
      · exfalso; apply hnot
        refine ⟨(idx.1, idx.2.1, idx.2.2.1, idx.2.2.2 - 1), ?_⟩
        rcases idx with ⟨i', j', k', l'⟩
        simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hl0)]
  simpa [a'] using congr_fun (normalCoeff_unique (quadricEq * q) a' hsum_a').symm (i, j, k, l)

end Papers.arxiv_2405_10898
