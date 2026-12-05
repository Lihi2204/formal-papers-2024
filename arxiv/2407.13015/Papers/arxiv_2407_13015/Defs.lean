module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno De Paula Miranda, Jean Lelis, "On the
   Exceptional Sets of $p$-adic Transcendental Analytic Functions", arXiv:2407.13015v1,
   https://arxiv.org/abs/2407.13015v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.RingTheory.PowerSeries.Entire.Eval
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
public import TauCeti.RingTheory.PowerSeries.Radius
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Strassmann

import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Shared Definitions for `arxiv-2407.13015`

Core definitions and canonical carrier bridges for the formalization of De Paula Miranda and Lelis,
*On the Exceptional Sets of $p$-adic Transcendental Analytic Functions* (`arXiv:2407.13015`).

## Main declarations

* `Papers.«arxiv-2407.13015».algSubfield`: the subfield $\overline{\mathbb{Q}}$ of elements in
  $\mathbb{C}_p$ algebraic over $\mathbb{Q}$.
* `Papers.«arxiv-2407.13015».exceptionalSet`: the exceptional set $S_f$ of a power series
  $f \in \mathbb{C}_p[[z]]$.
* `Papers.«arxiv-2407.13015».isTranscendentalAnalytic`: $p$-adic transcendence of $f$ over
  $\mathbb{C}_p[z]$ on its open disc of convergence.
* `Papers.«arxiv-2407.13015».isAlgebraicOverSubfield`: algebraicity of $f$ over $K[z]$ for a
  subfield $K \le \mathbb{C}_p$.
* `Papers.«arxiv-2407.13015».isAlgebraicOfDegree`: algebraicity of $f$ of minimal total degree
  $n$ over $K[z]$.
* `Papers.«arxiv-2407.13015».isConjClosedInBall`: closure of $S \subseteq \overline{\mathbb{Q}}
  \cap B(0, \rho)$ under $\mathbb{Q}$-conjugation inside $B(0, \rho)$.

## Source correspondence

* `main.tex:188-192`: definition of $p$-adic transcendental analytic function.
* `main.tex:207-215`: exceptional set $S_f$ and $A_\rho[[z]]$.
* `main.tex:222-224`: algebraic-conjugation closure of $S$ in Theorem 1 (`theo1`).
* `main.tex:284-310`: algebraicity of total degree $n$ over $\mathbb{K}[z]$ in Lemma 1.
-/

public section

open scoped Topology ENNReal NNReal
open PowerSeries

namespace Papers.arxiv_2407_13015

section Definitions

/-- The subfield of elements in `ℂ_[p]` that are algebraic over `ℚ`. -/
noncomputable def algSubfield (p : ℕ) [Fact p.Prime] : Subfield ℂ_[p] :=
  (algebraicClosure ℚ ℂ_[p]).toSubfield

theorem algSubfield_def (p : ℕ) [Fact p.Prime] :
    algSubfield p = (algebraicClosure ℚ ℂ_[p]).toSubfield := by
  rfl

@[simp]
theorem mem_algSubfield {p : ℕ} [Fact p.Prime] {x : ℂ_[p]} :
    x ∈ algSubfield p ↔ IsAlgebraic ℚ x := by
  exact mem_algebraicClosure_iff

/-- Countability of `algSubfield p`. -/
theorem countable_algSubfield (p : ℕ) [Fact p.Prime] : Countable (algSubfield p) :=
  ((Algebraic.countable ℚ ℂ_[p]).mono fun _ hx ↦ mem_algSubfield.mp hx).to_subtype

/-- The set of rational numbers embedded into `ℂ_[p]`. -/
noncomputable def ratSet (p : ℕ) [Fact p.Prime] : Set ℂ_[p] :=
  Set.range ((↑) : ℚ → ℂ_[p])

theorem ratSet_def (p : ℕ) [Fact p.Prime] :
    ratSet p = Set.range ((↑) : ℚ → ℂ_[p]) := by
  rfl

@[simp]
theorem mem_ratSet {p : ℕ} [Fact p.Prime] {x : ℂ_[p]} :
    x ∈ ratSet p ↔ ∃ q : ℚ, (q : ℂ_[p]) = x := by
  rfl

/-- The set of integers embedded into `ℂ_[p]`. -/
noncomputable def intSet (p : ℕ) [Fact p.Prime] : Set ℂ_[p] :=
  Set.range ((↑) : ℤ → ℂ_[p])

theorem intSet_def (p : ℕ) [Fact p.Prime] :
    intSet p = Set.range ((↑) : ℤ → ℂ_[p]) := by
  rfl

@[simp]
theorem mem_intSet {p : ℕ} [Fact p.Prime] {x : ℂ_[p]} :
    x ∈ intSet p ↔ ∃ m : ℤ, (m : ℂ_[p]) = x := by
  rfl

theorem intSet_subset_ratSet (p : ℕ) [Fact p.Prime] : intSet p ⊆ ratSet p := by
  rintro _ ⟨m, rfl⟩
  exact ⟨m, by simp⟩

theorem ratSet_subset_isAlgebraic (p : ℕ) [Fact p.Prime] :
    ratSet p ⊆ {x : ℂ_[p] | IsAlgebraic ℚ x} := by
  rintro _ ⟨q, rfl⟩
  exact isAlgebraic_algebraMap q

section PowerSeriesDefs

variable {p : ℕ} [Fact p.Prime]

/-- The exceptional set `S_f = {α ∈ B(0, f.radius) ∩ Qbar : f(α) ∈ Qbar}`. -/
noncomputable def exceptionalSet (f : PowerSeries ℂ_[p]) : Set ℂ_[p] :=
  {α : ℂ_[p] | ‖α‖ₑ < f.radius ∧ IsAlgebraic ℚ α ∧ IsAlgebraic ℚ (f.evalAt α)}

theorem exceptionalSet_def (f : PowerSeries ℂ_[p]) :
    exceptionalSet f =
      {α : ℂ_[p] | ‖α‖ₑ < f.radius ∧ IsAlgebraic ℚ α ∧ IsAlgebraic ℚ (f.evalAt α)} := by
  rfl

@[simp]
theorem mem_exceptionalSet {f : PowerSeries ℂ_[p]} {α : ℂ_[p]} :
    α ∈ exceptionalSet f ↔ ‖α‖ₑ < f.radius ∧ IsAlgebraic ℚ α ∧ IsAlgebraic ℚ (f.evalAt α) := by
  rfl

/-- A power series `f` over `ℂ_[p]` is transcendental analytic over `ℂ_[p][z]` on `B(0, f.radius)`
if only the zero polynomial in `ℂ_[p][X, Y]` annihilates `(z, f(z))` on `B(0, f.radius)`. -/
noncomputable def isTranscendentalAnalytic (f : PowerSeries ℂ_[p]) : Prop :=
  ∀ P : MvPolynomial (Fin 2) ℂ_[p],
    (∀ z : ℂ_[p], ‖z‖ₑ < f.radius → MvPolynomial.eval ![z, f.evalAt z] P = 0) → P = 0

theorem isTranscendentalAnalytic_def (f : PowerSeries ℂ_[p]) :
    isTranscendentalAnalytic f ↔
      ∀ P : MvPolynomial (Fin 2) ℂ_[p],
        (∀ z : ℂ_[p], ‖z‖ₑ < f.radius → MvPolynomial.eval ![z, f.evalAt z] P = 0) → P = 0 := by
  rfl

/-- A power series `f` over `ℂ_[p]` is algebraic over `K[z]` for a subfield `K ≤ ℂ_[p]` if a
nonzero polynomial `P ∈ K[X, Y]` satisfies `P(z, f(z)) = 0` for all `z ∈ B(0, f.radius)`. -/
noncomputable def isAlgebraicOverSubfield (K : Subfield ℂ_[p]) (f : PowerSeries ℂ_[p]) : Prop :=
  ∃ P : MvPolynomial (Fin 2) K,
    P ≠ 0 ∧
      ∀ z : ℂ_[p], ‖z‖ₑ < f.radius →
        MvPolynomial.eval ![z, f.evalAt z] (MvPolynomial.map K.subtype P) = 0

theorem isAlgebraicOverSubfield_def (K : Subfield ℂ_[p]) (f : PowerSeries ℂ_[p]) :
    isAlgebraicOverSubfield K f ↔
      ∃ P : MvPolynomial (Fin 2) K,
        P ≠ 0 ∧
          ∀ z : ℂ_[p], ‖z‖ₑ < f.radius →
            MvPolynomial.eval ![z, f.evalAt z] (MvPolynomial.map K.subtype P) = 0 := by
  rfl

/-- A power series `f` over `ℂ_[p]` is algebraic of total degree `n` over `K[z]` if `n` is the
minimal total degree among nonzero polynomials `P ∈ K[X, Y]` vanishing on `(z, f(z))` for all
`z ∈ B(0, f.radius)`. -/
noncomputable def isAlgebraicOfDegree
    (K : Subfield ℂ_[p]) (f : PowerSeries ℂ_[p]) (n : ℕ) : Prop :=
  (∃ P : MvPolynomial (Fin 2) K,
      P ≠ 0 ∧
        P.totalDegree = n ∧
        ∀ z : ℂ_[p], ‖z‖ₑ < f.radius →
          MvPolynomial.eval ![z, f.evalAt z] (MvPolynomial.map K.subtype P) = 0) ∧
    ∀ Q : MvPolynomial (Fin 2) K,
      Q ≠ 0 →
      (∀ z : ℂ_[p], ‖z‖ₑ < f.radius →
        MvPolynomial.eval ![z, f.evalAt z] (MvPolynomial.map K.subtype Q) = 0) →
      n ≤ Q.totalDegree

theorem isAlgebraicOfDegree_def (K : Subfield ℂ_[p]) (f : PowerSeries ℂ_[p]) (n : ℕ) :
    isAlgebraicOfDegree K f n ↔
      (∃ P : MvPolynomial (Fin 2) K,
          P ≠ 0 ∧
            P.totalDegree = n ∧
            ∀ z : ℂ_[p], ‖z‖ₑ < f.radius →
              MvPolynomial.eval ![z, f.evalAt z] (MvPolynomial.map K.subtype P) = 0) ∧
        ∀ Q : MvPolynomial (Fin 2) K,
          Q ≠ 0 →
          (∀ z : ℂ_[p], ‖z‖ₑ < f.radius →
            MvPolynomial.eval ![z, f.evalAt z] (MvPolynomial.map K.subtype Q) = 0) →
          n ≤ Q.totalDegree := by
  rfl

end PowerSeriesDefs

/-- Closure of `S ⊆ Qbar ∩ B(0, ρ)` under `ℚ`-conjugation inside `B(0, ρ)`. -/
def isConjClosedInBall (p : ℕ) [Fact p.Prime] (ρ : ℝ≥0∞) (S : Set ℂ_[p]) : Prop :=
  ∀ α ∈ S, ∀ β : ℂ_[p], IsAlgebraic ℚ β → ‖β‖ₑ < ρ → minpoly ℚ β = minpoly ℚ α → β ∈ S

theorem isConjClosedInBall_def (p : ℕ) [Fact p.Prime] (ρ : ℝ≥0∞) (S : Set ℂ_[p]) :
    isConjClosedInBall p ρ S ↔
      ∀ α ∈ S, ∀ β : ℂ_[p], IsAlgebraic ℚ β → ‖β‖ₑ < ρ → minpoly ℚ β = minpoly ℚ α → β ∈ S := by
  rfl

end Definitions

section Bridges

variable {p : ℕ} [Fact p.Prime]

/-- Equivalence between `isTranscendentalAnalytic f` and not being algebraic over `⊤ : Subfield
ℂ_[p]`. -/
theorem isTranscendentalAnalytic_iff_not_isAlgebraicOver_top (f : PowerSeries ℂ_[p]) :
    isTranscendentalAnalytic f ↔ ¬isAlgebraicOverSubfield (⊤ : Subfield ℂ_[p]) f := by
  constructor
  · rintro hf ⟨P, hP, hPz⟩
    apply hP
    have hmap : MvPolynomial.map (⊤ : Subfield ℂ_[p]).subtype P = 0 :=
      hf _ hPz
    exact MvPolynomial.map_injective _ (fun _ _ h ↦ Subtype.ext h) (by simpa using hmap)
  · intro hf P hPz
    by_contra hP
    apply hf
    let e : ℂ_[p] ≃+* (⊤ : Subfield ℂ_[p]) := (Subfield.topEquiv).symm
    refine ⟨MvPolynomial.map e.toRingHom P, ?_, ?_⟩
    · intro h0
      apply hP
      have h1 := congrArg (MvPolynomial.map e.symm.toRingHom) h0
      have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id ℂ_[p] := by
        ext x
        simp [e]
      rw [MvPolynomial.map_map, hcomp, MvPolynomial.map_id, map_zero] at h1
      exact h1
    · intro z hz
      have hcomp :
          (⊤ : Subfield ℂ_[p]).subtype.comp e.toRingHom = RingHom.id ℂ_[p] := by
        ext x
        rfl
      rw [MvPolynomial.map_map, hcomp, MvPolynomial.map_id]
      exact hPz z hz

/-- Every algebraic power series over `ℂ_[p]` has some minimal algebraic degree `n` over `⊤`. -/
theorem exists_isAlgebraicOfDegree_top {f : PowerSeries ℂ_[p]}
    (hf : isAlgebraicOverSubfield (⊤ : Subfield ℂ_[p]) f) :
    ∃ n : ℕ, isAlgebraicOfDegree (⊤ : Subfield ℂ_[p]) f n := by
  classical
  let S : Set ℕ :=
    {d : ℕ | ∃ P : MvPolynomial (Fin 2) (⊤ : Subfield ℂ_[p]),
      P ≠ 0 ∧ P.totalDegree = d ∧
      ∀ z : ℂ_[p], ‖z‖ₑ < f.radius →
        MvPolynomial.eval ![z, f.evalAt z]
          (MvPolynomial.map (⊤ : Subfield ℂ_[p]).subtype P) = 0}
  obtain ⟨P, hP0, hPz⟩ := hf
  have hne : S.Nonempty := ⟨P.totalDegree, P, hP0, rfl, hPz⟩
  refine ⟨sInf S, Nat.sInf_mem hne, fun Q hQ0 hQz ↦ ?_⟩
  exact Nat.sInf_le ⟨Q, hQ0, rfl, hQz⟩

/-- The norm of a rational number cast into `ℂ_[p]` agrees with its `ℚ_[p]` norm. -/
theorem norm_ratCast_eq_padic (q : ℚ) : ‖(q : ℂ_[p])‖ = ‖(q : ℚ_[p])‖ := by
  have hq : algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap ℚ_[p] (PadicAlgCl p) (q : ℚ_[p])) =
      (q : ℂ_[p]) := by
    rw [← IsScalarTower.algebraMap_apply, map_ratCast]
  have h := PadicComplex.norm_extends' (p := p) (q : ℚ_[p])
  rw [show (((q : ℚ_[p]) : PadicAlgCl p) : ℂ_[p]) = (q : ℂ_[p]) from hq] at h
  exact h

/-- Every integer cast into `ℂ_[p]` has norm at most `1`. -/
theorem norm_intCast_le_one (m : ℤ) : ‖(m : ℂ_[p])‖ ≤ 1 := by
  have hm : algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap ℚ_[p] (PadicAlgCl p) (m : ℚ_[p])) =
      (m : ℂ_[p]) := by
    rw [← IsScalarTower.algebraMap_apply, map_intCast]
  have h := PadicComplex.norm_extends' (p := p) (m : ℚ_[p])
  rw [show (((m : ℚ_[p]) : PadicAlgCl p) : ℂ_[p]) = (m : ℂ_[p]) from hm] at h
  rw [h]
  exact Padic.norm_int_le_one m

/-- If `‖z‖ₑ < f.radius`, then `f` is restricted on the closed ball of radius `‖z‖`. -/
theorem isRestricted_of_enorm_lt_radius {f : PowerSeries ℂ_[p]} {z : ℂ_[p]}
    (hz : ‖z‖ₑ < f.radius) : f.IsRestricted ‖z‖ :=
  PowerSeries.isRestricted_of_lt_radius (by simpa using hz)

/-- If `‖z‖ₑ < f.radius`, then `∑' n, f.coeff n * z ^ n = f.evalAt z`. -/
theorem hasSum_evalAt_of_enorm_lt_radius {f : PowerSeries ℂ_[p]} {z : ℂ_[p]}
    (hz : ‖z‖ₑ < f.radius) :
    HasSum (fun n ↦ f.coeff n * z ^ n) (f.evalAt z) := by
  have hr := (isRestricted_of_enorm_lt_radius hz).hasSum_evalAt (b := z) le_rfl
  simpa [smul_eq_mul] using hr

/-- Adding an entire power series preserves the radius of convergence. -/
theorem radius_add_of_isEntire {g h : PowerSeries ℂ_[p]} (hh : h.IsEntire) :
    (g + h).radius = g.radius := by
  have hht : h.radius = ⊤ := PowerSeries.radius_eq_top_iff.mpr hh
  have h1 : g.radius ≤ (g + h).radius := by
    simpa [hht] using PowerSeries.min_radius_le_radius_add g h
  have h2 : (g + h).radius ≤ g.radius := by
    have hneg : (-h).radius = ⊤ := PowerSeries.radius_eq_top_iff.mpr hh.neg
    have hsub := PowerSeries.min_radius_le_radius_add (g + h) (-h)
    simpa [hneg, add_assoc] using hsub
  exact le_antisymm h2 h1

end Bridges

/-- If `0 < ρ` in `ℝ≥0∞`, there exists a real `r > 0` with `(‖r‖ₑ) < ρ`. -/
theorem exists_pos_real_ofReal_lt {ρ : ℝ≥0∞} (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ (‖r‖ₑ) < ρ := by
  obtain ⟨r, hr0, hrρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hρ
  have hr_pos : (0 : ℝ≥0) < r := ENNReal.coe_pos.mp hr0
  refine ⟨r, NNReal.coe_pos.mpr hr_pos, ?_⟩
  simpa [Real.eNorm_eq_ofReal_abs, abs_of_pos (NNReal.coe_pos.mpr hr_pos)] using hrρ

/-- Every open ball `{z : ℂ_[p] | ‖z‖ₑ < ρ}` with `0 < ρ` is uncountable. -/
theorem uncountable_ball_enorm (p : ℕ) [Fact p.Prime] {ρ : ℝ≥0∞} (hρ : 0 < ρ) :
    ¬Countable {z : ℂ_[p] | ‖z‖ₑ < ρ} := by
  obtain ⟨r, hr0, hrρ⟩ := exists_pos_real_ofReal_lt hρ
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hpinv_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  obtain ⟨k : ℕ, hk⟩ := exists_pow_lt_of_lt_one hr0 hpinv_lt
  let w : ℂ_[p] := (p : ℂ_[p]) ^ (k + 1)
  have hw_norm : ‖w‖ = ((p : ℝ)⁻¹) ^ (k + 1) := by
    simp [w, PadicComplex.norm_p]
  have hw_lt : ‖w‖ < r := by
    rw [hw_norm]
    calc ((p : ℝ)⁻¹) ^ (k + 1) ≤ ((p : ℝ)⁻¹) ^ k :=
          pow_le_pow_of_le_one hpinv_pos.le hpinv_lt.le (Nat.le_succ k)
      _ < r := hk
  let s : (ℕ → Bool) → ℕ → ℂ_[p] := fun b n ↦
    (if b n then (1 : ℂ_[p]) else 0) * (p : ℂ_[p]) ^ n
  let φ : (ℕ → Bool) → ℂ_[p] := fun b ↦ w * ∑' n : ℕ, s b n
  have hsumm : ∀ b : ℕ → Bool, Summable (s b) := by
    intro b
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ n)
      (summable_geometric_of_lt_one hpinv_pos.le hpinv_lt) (fun n ↦ ?_)
    dsimp only [s]
    split_ifs <;> simp [PadicComplex.norm_p]
  have hmem : ∀ b : ℕ → Bool, ‖φ b‖ₑ < ρ := by
    intro b
    have hle1 : ‖∑' n : ℕ, s b n‖ ≤ 1 := by
      refine IsUltrametricDist.norm_tsum_le_of_forall_le (fun n ↦ ?_)
      dsimp only [s]
      split_ifs
      · simp only [one_mul, norm_pow, PadicComplex.norm_p]
        exact pow_le_one₀ hpinv_pos.le hpinv_lt.le
      · simp
    have hnorm_lt : ‖φ b‖ < r := by
      dsimp only [φ]
      rw [norm_mul]
      calc ‖w‖ * ‖∑' n : ℕ, s b n‖ ≤ ‖w‖ * 1 :=
            mul_le_mul_of_nonneg_left hle1 (norm_nonneg w)
        _ = ‖w‖ := mul_one _
        _ < r := hw_lt
    have henorm_lt : ‖φ b‖ₑ < ‖r‖ₑ := by
      rw [← eNorm_norm (φ b), Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (norm_nonneg _), abs_of_pos hr0]
      exact ENNReal.ofReal_lt_ofReal_iff hr0 |>.mpr hnorm_lt
    exact henorm_lt.trans hrρ
  have hinj : Function.Injective φ := by
    intro b₁ b₂ hφ
    by_contra hne
    have hw_ne : w ≠ 0 := by
      have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      exact pow_ne_zero _ hp0
    have hsum_eq : ∑' n : ℕ, s b₁ n = ∑' n : ℕ, s b₂ n := mul_left_cancel₀ hw_ne hφ
    have hsub_zero : ∑' n : ℕ, (s b₁ n - s b₂ n) = 0 := by
      rw [(hsumm b₁).tsum_sub (hsumm b₂), hsum_eq, sub_self]
    have hdiff : ∃ n : ℕ, b₁ n ≠ b₂ n := Function.ne_iff.mp hne
    let n₀ : ℕ := Nat.find hdiff
    have hn₀ : b₁ n₀ ≠ b₂ n₀ := Nat.find_spec hdiff
    have hsplit := ((hsumm b₁).sub (hsumm b₂)).sum_add_tsum_nat_add (n₀ + 1)
    rw [hsub_zero] at hsplit
    have hprefix : ∑ n ∈ Finset.range (n₀ + 1), (s b₁ n - s b₂ n) = s b₁ n₀ - s b₂ n₀ := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
      intro n hn
      have hbn : b₁ n = b₂ n := by
        by_contra hcon
        exact Nat.lt_irrefl n ((Finset.mem_range.mp hn).trans_le (Nat.find_min' hdiff hcon))
      simp [s, hbn]
    rw [hprefix] at hsplit
    have hrel : s b₁ n₀ - s b₂ n₀ = -∑' m : ℕ, (s b₁ (m + (n₀ + 1)) - s b₂ (m + (n₀ + 1))) :=
      eq_neg_of_add_eq_zero_left hsplit
    have hnorm_lhs : ‖s b₁ n₀ - s b₂ n₀‖ = ((p : ℝ)⁻¹) ^ n₀ := by
      dsimp only [s]
      rw [← sub_mul, norm_mul, norm_pow, PadicComplex.norm_p]
      cases hb1 : b₁ n₀ <;> cases hb2 : b₂ n₀
      · exact absurd (hb1.trans hb2.symm) hn₀
      · simp
      · simp
      · exact absurd (hb1.trans hb2.symm) hn₀
    have hnorm_rhs : ‖-∑' m : ℕ, (s b₁ (m + (n₀ + 1)) - s b₂ (m + (n₀ + 1)))‖ ≤
        ((p : ℝ)⁻¹) ^ (n₀ + 1) := by
      rw [norm_neg]
      refine IsUltrametricDist.norm_tsum_le_of_forall_le (fun m ↦ ?_)
      dsimp only [s]
      rw [← sub_mul, norm_mul, norm_pow, PadicComplex.norm_p]
      have hcoeff : ‖(if b₁ (m + (n₀ + 1)) then (1 : ℂ_[p]) else 0) -
          (if b₂ (m + (n₀ + 1)) then (1 : ℂ_[p]) else 0)‖ ≤ 1 := by
        split_ifs <;> simp
      calc ‖(if b₁ (m + (n₀ + 1)) then (1 : ℂ_[p]) else 0) -
            (if b₂ (m + (n₀ + 1)) then (1 : ℂ_[p]) else 0)‖ * ((p : ℝ)⁻¹) ^ (m + (n₀ + 1))
          ≤ 1 * ((p : ℝ)⁻¹) ^ (m + (n₀ + 1)) :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = ((p : ℝ)⁻¹) ^ (m + (n₀ + 1)) := one_mul _
        _ ≤ ((p : ℝ)⁻¹) ^ (n₀ + 1) :=
            pow_le_pow_of_le_one hpinv_pos.le hpinv_lt.le (Nat.le_add_left _ _)
    have hlt_pow : ((p : ℝ)⁻¹) ^ (n₀ + 1) < ((p : ℝ)⁻¹) ^ n₀ := by
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos hpinv_pos n₀) hpinv_lt
    linarith [hrel ▸ hnorm_lhs]
  intro hc
  let ψ : (ℕ → Bool) → {z : ℂ_[p] | ‖z‖ₑ < ρ} := fun b ↦ ⟨φ b, hmem b⟩
  have hψ : Function.Injective ψ := fun b₁ b₂ h ↦ hinj (congrArg Subtype.val h)
  have hcb : Countable (ℕ → Bool) := hψ.countable
  obtain ⟨f, hf⟩ := @exists_surjective_nat (ℕ → Bool) ⟨fun _ ↦ false⟩ hcb
  obtain ⟨n, hn⟩ := hf (fun m ↦ !(f m m))
  have hcontra := congrFun hn n
  simp at hcontra

end Papers.arxiv_2407_13015
