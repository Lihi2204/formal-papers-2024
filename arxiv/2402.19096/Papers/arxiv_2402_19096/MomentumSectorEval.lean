module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathon Riddell, Curt von Keyserlingk,
   Tomaž Prosen, Bruno Bertini, "Structural Stability Hypothesis of Dual Unitary Quantum Chaos",
   arXiv:2402.19096 (v2), https://arxiv.org/abs/2402.19096, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19096.DoubleMomentum
public import Papers.arxiv_2402_19096.MinimalModel
import Mathlib.Algebra.Ring.GeomSum

/-!
# Double-Momentum Orbit Basis and Symmetry-Resolved Matrix Evaluation (Appendix C)

Formalizes Appendix C (`sec:doublemoneta`) of `arXiv:2402.19096v2`
(*"Structural Stability Hypothesis of Dual Unitary Quantum Chaos"*): two-site shift orbit periods
`twoSitePeriod`, momentum-sector orbit states `|f_\nu\rangle` (`orbitBasisState`),
orthonormality and sector completeness, operator expansion `eq:Uopsi`, symmetry-resolved
matrix elements `eq:resolveU`, product-channel factorization,
bilinear sector matrix update `A^{(\nu)} C A^{(-\nu')\dagger}`, and the
`Z`-axis disorder projector action `O_0^{(3)} |f_\nu\rangle |b_{\nu'}\rangle`.

## Main declarations
- `twoShiftState`, `twoSitePeriod`, `twoSitePeriod_dvd_t`: minimal positive two-site period `L_f`
  of a computational basis state `f`, proving `L_f ∣ t` (and `L_f ≤ t`).
- `orbitReps`, `sectorOrbitReps`, `orbitBasisState`: representative orbit basis `|f_\nu\rangle`,
  pairwise orthonormality, and completeness on the `Y^{(\nu)}` sector.
- `evenBrickLayer_mulVec_orbitExpansion`: `\tilde{\mathbb{U}}_o |\psi_\nu\rangle` (`eq:Uopsi`).
- `orbitBasisState_evenBrickLayer_matrixElem`: `\langle m_\nu | \tilde{\mathbb{U}}_o | f_\nu
  \rangle` (`eq:resolveU`).
- `computationalBasis_evenBrickLayer_matrixElem`: factorization `\prod_{j=0}^{t-1}` (Appendix C).
- `sectorResolvedMatrix`, `kronecker_conj_mulVec_sectorState`: doubled operator update
  `A^{(\nu)} C A^{(-\nu')\dagger}` (Appendix C).
- `minimalDisorderProj_zero_two_mulVec_orbitTensor`: action of `O_0^{(3)}` on
  `|f_\nu\rangle |b_{\nu'}\rangle` (Appendix C).

## Source correspondence
- `arxiv_2.tex` (`arXiv:2402.19096v2`), Appendix C (`sec:doublemoneta`, Eqs. `eq:Uopsi`,
  `eq:resolveU`).
-/

public section

open Matrix Complex
open scoped Kronecker

namespace Papers.arxiv_2402_19096

/-! ### 1. Two-Site Shift Action and Minimal Period `L_f` (Lines 1711–1713) -/

/-- Action of `r` two-site cyclic shifts `\Pi_{2t}^{2r}` on a computational-basis configuration
`f : Fin (2 * t) → Fin 2`. -/
def twoShiftState (t r : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) : Fin (2 * t) → Fin 2 :=
  let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  fun i ↦ f (finShift (2 * t) i (2 * r))

lemma twoShiftState_def (t r : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) :
    twoShiftState t r f =
      let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
      fun i ↦ f (finShift (2 * t) i (2 * r)) := by rfl

@[simp]
lemma twoShiftState_zero (t : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) :
    twoShiftState t 0 f = f := by
  ext1 i
  simp [twoShiftState_def, finShift_zero]

lemma twoShiftState_add (t a b : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) :
    twoShiftState t a (twoShiftState t b f) = twoShiftState t (a + b) f := by
  have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  ext1 i
  rw [twoShiftState_def, twoShiftState_def, twoShiftState_def]
  dsimp only
  rw [finShift_add, mul_add]

lemma twoShiftState_t (t : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) :
    twoShiftState t t f = f := by
  have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  ext1 i
  rw [twoShiftState_def]
  dsimp only
  congr 1
  ext
  simp [finShift_val, Nat.mod_eq_of_lt i.2]

lemma siteShift_two_mul_pow_mulVec_single (t r : ℕ) [NeZero t]
    (f : Fin (2 * t) → Fin 2) :
    let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
    siteShift (2 * t) ^ (2 * r) *ᵥ Pi.single f (1 : ℂ) =
      Pi.single (twoShiftState t r f) (1 : ℂ) := by
  dsimp only
  ext σ
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single f]
  · rw [Pi.single_eq_same, mul_one, siteShift_pow_apply, Pi.single_apply, eq_comm]
    rfl
  · intro τ _ hτ
    simp [Pi.single_eq_of_ne hτ]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

private lemma exists_twoShiftPeriod_mem (t : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) :
    ((Finset.Icc 1 t).filter fun L ↦ twoShiftState t L f = f).Nonempty :=
  ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨NeZero.pos t, le_rfl⟩, twoShiftState_t t f⟩⟩

/-- Minimal positive two-site period `L_f ≥ 1` of a basis configuration `f` (`\Pi_{2t}^{2 L_f}
|f\rangle = |f\rangle`, line 1713). -/
def twoSitePeriod (t : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) : ℕ :=
  ((Finset.Icc 1 t).filter fun L ↦ twoShiftState t L f = f).min'
    (exists_twoShiftPeriod_mem t f)

lemma twoSitePeriod_pos (t : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) :
    0 < twoSitePeriod t f := by
  have hmem := ((Finset.Icc 1 t).filter fun L ↦ twoShiftState t L f = f).min'_mem
    (exists_twoShiftPeriod_mem t f)
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1

lemma twoSitePeriod_le_t (t : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) :
    twoSitePeriod t f ≤ t := by
  have hmem := ((Finset.Icc 1 t).filter fun L ↦ twoShiftState t L f = f).min'_mem
    (exists_twoShiftPeriod_mem t f)
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2

lemma twoShiftState_twoSitePeriod (t : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) :
    twoShiftState t (twoSitePeriod t f) f = f := by
  have hmem := ((Finset.Icc 1 t).filter fun L ↦ twoShiftState t L f = f).min'_mem
    (exists_twoShiftPeriod_mem t f)
  exact (Finset.mem_filter.mp hmem).2

private lemma twoSitePeriod_le_of_pos (t : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2)
    {L : ℕ} (hLpos : 0 < L) (hL : twoShiftState t L f = f) :
    twoSitePeriod t f ≤ L := by
  by_cases hLt : L ≤ t
  · exact Finset.min'_le _ L (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hLpos, hLt⟩, hL⟩)
  · exact le_trans (twoSitePeriod_le_t t f) (le_of_not_ge hLt)

lemma twoShiftState_mul_twoSitePeriod (t q : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) :
    twoShiftState t (q * twoSitePeriod t f) f = f := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [add_mul q 1 (twoSitePeriod t f), one_mul, add_comm (q * twoSitePeriod t f),
      ← twoShiftState_add, ih, twoShiftState_twoSitePeriod]

theorem twoShiftState_eq_self_iff_dvd (t k : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) :
    twoShiftState t k f = f ↔ twoSitePeriod t f ∣ k := by
  constructor
  · intro hk
    let L := twoSitePeriod t f
    have hLpos : 0 < L := twoSitePeriod_pos t f
    have hrem_eq : twoShiftState t (k % L) f = f := by
      have hdiv : k % L + (k / L) * L = k := by
        rw [add_comm, mul_comm]
        exact Nat.div_add_mod k L
      calc twoShiftState t (k % L) f
          = twoShiftState t (k % L) (twoShiftState t ((k / L) * L) f) := by
            rw [twoShiftState_mul_twoSitePeriod]
        _ = twoShiftState t (k % L + (k / L) * L) f := twoShiftState_add t _ _ f
        _ = twoShiftState t k f := by rw [hdiv]
        _ = f := hk
    by_cases h0 : k % L = 0
    · exact Nat.dvd_of_mod_eq_zero h0
    · have hle := twoSitePeriod_le_of_pos t f (Nat.pos_of_ne_zero h0) hrem_eq
      exact absurd hle (not_le_of_gt (Nat.mod_lt k hLpos))
  · rintro ⟨q, rfl⟩
    rw [mul_comm (twoSitePeriod t f) q]
    exact twoShiftState_mul_twoSitePeriod t q f

/-- Exact divisibility of the minimal two-site period `L_f` into `t` (repairing line 1713's
description "integer multiples of `t`"): `L_f ∣ t` and `1 ≤ L_f ≤ t`. -/
theorem twoSitePeriod_dvd_t (t : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) :
    twoSitePeriod t f ∣ t :=
  (twoShiftState_eq_self_iff_dvd t t f).mp (twoShiftState_t t f)

lemma twoShiftState_mod_twoSitePeriod (t k : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) :
    twoShiftState t (k % twoSitePeriod t f) f = twoShiftState t k f := by
  let L := twoSitePeriod t f
  have hdiv : k % L + (k / L) * L = k := by
    rw [add_comm, mul_comm]
    exact Nat.div_add_mod k L
  calc twoShiftState t (k % L) f
      = twoShiftState t (k % L) (twoShiftState t ((k / L) * L) f) := by
        rw [twoShiftState_mul_twoSitePeriod]
    _ = twoShiftState t (k % L + (k / L) * L) f := twoShiftState_add t _ _ f
    _ = twoShiftState t k f := by rw [hdiv]

lemma twoShiftState_injOn_fin (t : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2)
    (r₁ r₂ : Fin (twoSitePeriod t f)) :
    twoShiftState t r₁.1 f = twoShiftState t r₂.1 f ↔ r₁ = r₂ := by
  constructor
  · intro h
    let L := twoSitePeriod t f
    have haux : ∀ a b : Fin L, a.1 ≤ b.1 →
        twoShiftState t a.1 f = twoShiftState t b.1 f → a = b := by
      intro a b hab heq
      have hshift := congrArg (twoShiftState t (L - a.1)) heq
      have hL_l : L - a.1 + a.1 = L := Nat.sub_add_cancel a.2.le
      have hL_r : L - a.1 + b.1 = (b.1 - a.1) + L := by omega
      rw [twoShiftState_add, twoShiftState_add, hL_l, twoShiftState_twoSitePeriod,
        hL_r, ← twoShiftState_add, twoShiftState_twoSitePeriod] at hshift
      have hdvd : L ∣ (b.1 - a.1) := (twoShiftState_eq_self_iff_dvd t (b.1 - a.1) f).mp hshift.symm
      have hsub0 : b.1 - a.1 = 0 := by
        rcases hdvd with ⟨q, hq⟩
        have hlt : b.1 - a.1 < L := by omega
        rcases Nat.eq_zero_or_pos q with rfl | hqpos
        · simp only [Nat.mul_zero] at hq; exact hq
        · have : L ≤ L * q := Nat.le_mul_of_pos_right L hqpos
          omega
      exact Fin.ext (by omega)
    rcases le_total r₁.1 r₂.1 with hle | hle
    · exact haux r₁ r₂ hle h
    · exact (haux r₂ r₁ hle h.symm).symm
  · rintro rfl; rfl

/-! ### 2. Two-Site Shift Equivalence, Orbit Representatives, and Basis `|f_\nu\rangle` -/

/-- Two basis configurations lie in the same two-site cyclic shift orbit. -/
def twoShiftEquiv (t : ℕ) [NeZero t] (m f : Fin (2 * t) → Fin 2) : Prop :=
  ∃ r : ℕ, m = twoShiftState t r f

private lemma twoShiftState_mul_t (t q : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) :
    twoShiftState t (q * t) f = f := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [add_mul q 1 t, one_mul, add_comm (q * t), ← twoShiftState_add, ih, twoShiftState_t]

private lemma twoShiftEquiv_equivalence (t : ℕ) [NeZero t] : Equivalence (twoShiftEquiv t) where
  refl f := ⟨0, (twoShiftState_zero t f).symm⟩
  symm := by
    rintro m f ⟨r, rfl⟩
    let k := t - r % t
    refine ⟨k, ?_⟩
    rw [twoShiftState_add]
    have hdiv := Nat.mod_add_div r t
    have hmul : k + r = (r / t + 1) * t := by
      have hk : k + r % t = t := Nat.sub_add_cancel (Nat.mod_lt r (NeZero.pos t)).le
      calc k + r = k + (r % t + t * (r / t)) := by rw [hdiv]
        _ = (k + r % t) + t * (r / t) := by ring
        _ = t + t * (r / t) := by rw [hk]
        _ = (r / t + 1) * t := by ring
    rw [hmul, twoShiftState_mul_t]
  trans := by
    rintro a b c ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
    exact ⟨r₁ + r₂, twoShiftState_add t r₁ r₂ c⟩

/-- Setoid partitioning computational basis configurations into two-site cyclic shift orbits. -/
def twoShiftSetoid (t : ℕ) [NeZero t] : Setoid (Fin (2 * t) → Fin 2) where
  r := twoShiftEquiv t
  iseqv := twoShiftEquiv_equivalence t

/-- Canonical representative of the two-site cyclic shift orbit of `f`. -/
noncomputable def orbitRep (t : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) : Fin (2 * t) → Fin 2 :=
  Quotient.out (Quotient.mk (twoShiftSetoid t) f)

lemma orbitRep_equiv (t : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) :
    twoShiftEquiv t f (orbitRep t f) :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (twoShiftSetoid t) f)).symm

/-- Canonical finite set of representatives across all two-site shift orbits. -/
noncomputable def orbitReps (t : ℕ) [NeZero t] : Finset (Fin (2 * t) → Fin 2) :=
  Finset.univ.image (orbitRep t)

lemma orbitRep_mem_orbitReps (t : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) :
    orbitRep t f ∈ orbitReps t :=
  Finset.mem_image_of_mem _ (Finset.mem_univ f)

lemma not_twoShiftEquiv_of_mem_orbitReps_ne (t : ℕ) [NeZero t]
    {m f : Fin (2 * t) → Fin 2} (hm : m ∈ orbitReps t) (hf : f ∈ orbitReps t) (hne : m ≠ f) :
    ¬ twoShiftEquiv t m f := by
  intro heq
  rw [orbitReps, Finset.mem_image] at hm hf
  rcases hm with ⟨m₀, _, rfl⟩
  rcases hf with ⟨f₀, _, rfl⟩
  have h1 : twoShiftEquiv t m₀ (orbitRep t m₀) := orbitRep_equiv t m₀
  have h2 : twoShiftEquiv t f₀ (orbitRep t f₀) := orbitRep_equiv t f₀
  have hmk : Quotient.mk (twoShiftSetoid t) m₀ = Quotient.mk (twoShiftSetoid t) f₀ :=
    Quotient.sound ((twoShiftEquiv_equivalence t).trans h1
      ((twoShiftEquiv_equivalence t).trans heq ((twoShiftEquiv_equivalence t).symm h2)))
  exact hne (congrArg Quotient.out hmk)

lemma twoSitePeriod_eq_of_twoShiftEquiv (t : ℕ) [NeZero t]
    {m f : Fin (2 * t) → Fin 2} (h : twoShiftEquiv t m f) :
    twoSitePeriod t m = twoSitePeriod t f := by
  rcases h with ⟨r, rfl⟩
  rcases (twoShiftEquiv_equivalence t).symm ⟨r, rfl⟩ with ⟨s, hs⟩
  have hiff : ∀ k : ℕ, twoShiftState t k (twoShiftState t r f) = twoShiftState t r f ↔
      twoShiftState t k f = f := fun k ↦ by
    constructor
    · intro hk
      calc twoShiftState t k f
          = twoShiftState t k (twoShiftState t (s + r) f) := by
            rw [← twoShiftState_add, ← hs]
        _ = twoShiftState t (s + k + r) f := by
            rw [twoShiftState_add]; congr 1; ring
        _ = twoShiftState t s (twoShiftState t k (twoShiftState t r f)) := by
            rw [twoShiftState_add, twoShiftState_add]
        _ = twoShiftState t s (twoShiftState t r f) := by rw [hk]
        _ = f := hs.symm
    · intro hk
      rw [twoShiftState_add, add_comm k r, ← twoShiftState_add, hk]
  have hdvd : twoSitePeriod t (twoShiftState t r f) ∣ twoSitePeriod t f ∧
      twoSitePeriod t f ∣ twoSitePeriod t (twoShiftState t r f) := by
    refine ⟨?_, ?_⟩
    · exact (twoShiftState_eq_self_iff_dvd t _ _).mp
        ((hiff _).mpr (twoShiftState_twoSitePeriod t f))
    · exact (twoShiftState_eq_self_iff_dvd t _ f).mp
        ((hiff _).mp (twoShiftState_twoSitePeriod t (twoShiftState t r f)))
  exact Nat.dvd_antisymm hdvd.1 hdvd.2

/-- Sector-admissible orbit representatives in momentum sector `\nu`: those whose period `L_f`
satisfies `t ∣ \nu * L_f` (so `e^{2\pi i \nu L_f / t} = 1`). -/
noncomputable def sectorOrbitReps (t : ℕ) [NeZero t] (ν : Fin t) :
    Finset (Fin (2 * t) → Fin 2) :=
  @Finset.filter _ (fun f ↦ (t : ℤ) ∣ (ν.1 : ℤ) * (twoSitePeriod t f : ℤ))
    (Classical.decPred _) (orbitReps t)

lemma mem_sectorOrbitReps_iff (t : ℕ) [NeZero t] (ν : Fin t) (f : Fin (2 * t) → Fin 2) :
    f ∈ sectorOrbitReps t ν ↔
      f ∈ orbitReps t ∧ (t : ℤ) ∣ (ν.1 : ℤ) * (twoSitePeriod t f : ℤ) :=
  @Finset.mem_filter _ (fun f ↦ (t : ℤ) ∣ (ν.1 : ℤ) * (twoSitePeriod t f : ℤ))
    (Classical.decPred _) (orbitReps t) f

lemma sectorOrbitReps_neg (t : ℕ) [NeZero t] (ν : Fin t) :
    sectorOrbitReps t (-ν) = sectorOrbitReps t ν := by
  ext f
  simp only [mem_sectorOrbitReps_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Fin.val_neg]
  by_cases h0 : ν = 0
  · subst h0; simp
  · have hlt : ν.1 < t := ν.2
    simp only [h0, ↓reduceIte]
    have hcast : ((t - ν.1 : ℕ) : ℤ) = (t : ℤ) - (ν.1 : ℤ) := Int.ofNat_sub hlt.le
    rw [hcast, sub_mul]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨(twoSitePeriod t f : ℤ) - k, ?_⟩
      linarith
    · rintro ⟨k, hk⟩
      refine ⟨(twoSitePeriod t f : ℤ) - k, ?_⟩
      linarith

/-- Equivalence casting `sectorOrbitReps t (-ν)` indices to `sectorOrbitReps t ν`. -/
noncomputable def sectorNegEquiv (t : ℕ) [NeZero t] (ν : Fin t) :
    ↥(sectorOrbitReps t (-ν)) ≃ ↥(sectorOrbitReps t ν) where
  toFun f := ⟨f.1, sectorOrbitReps_neg t ν ▸ f.2⟩
  invFun f := ⟨f.1, (sectorOrbitReps_neg t ν).symm ▸ f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Orbit momentum basis state `|f_\nu\rangle` from Eq. 1711:
`|f_\nu\rangle = \frac{1}{\sqrt{L_f}} \sum_{r=0}^{L_f - 1} e^{2\pi i \nu r / t} \Pi_{2t}^{2r}
|f\rangle`. -/
noncomputable def orbitBasisState (t : ℕ) [NeZero t]
    (f : Fin (2 * t) → Fin 2) (ν : Fin t) : (Fin (2 * t) → Fin 2) → ℂ :=
  let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  ((Real.sqrt (twoSitePeriod t f : ℝ) : ℂ)⁻¹) •
    ∑ r : Fin (twoSitePeriod t f),
      Complex.exp (2 * Real.pi * I * (r.1 : ℂ) * (ν.1 : ℂ) / (t : ℂ)) •
        (siteShift (2 * t) ^ (2 * r.1) *ᵥ Pi.single f (1 : ℂ))

lemma orbitBasisState_def (t : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) (ν : Fin t) :
    orbitBasisState t f ν =
      let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
      ((Real.sqrt (twoSitePeriod t f : ℝ) : ℂ)⁻¹) •
        ∑ r : Fin (twoSitePeriod t f),
          Complex.exp (2 * Real.pi * I * (r.1 : ℂ) * (ν.1 : ℂ) / (t : ℂ)) •
            (siteShift (2 * t) ^ (2 * r.1) *ᵥ Pi.single f (1 : ℂ)) := by rfl

private lemma rootPow_conj_eq (t : ℕ) [NeZero t] (r : ℕ) (ν : Fin t) :
    star (Complex.exp (2 * Real.pi * I * (r : ℂ) * (ν.1 : ℂ) / (t : ℂ))) =
      Complex.exp (2 * Real.pi * I * (r : ℂ) * ((-ν).1 : ℂ) / (t : ℂ)) := by
  have ht : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  rw [Complex.star_def, ← Complex.exp_conj]
  have h1 : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * I * (r : ℂ) * (ν.1 : ℂ) / (t : ℂ)) =
      -(2 * (Real.pi : ℂ) * I * (r : ℂ) * (ν.1 : ℂ) / (t : ℂ)) := by
    simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring
  rw [h1]
  rw [Fin.val_neg]
  by_cases h0 : ν = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    have hsub : ((t - ν.1 : ℕ) : ℂ) = (t : ℂ) - (ν.1 : ℂ) := by
      have : ν.1 ≤ t := ν.2.le
      rw [Nat.cast_sub this]
    have heq : 2 * (Real.pi : ℂ) * I * (r : ℂ) * ((t - ν.1 : ℕ) : ℂ) / (t : ℂ) =
        -(2 * (Real.pi : ℂ) * I * (r : ℂ) * (ν.1 : ℂ) / (t : ℂ)) +
          (r : ℂ) * (2 * (Real.pi : ℂ) * I) := by
      rw [hsub]; field_simp [ht]; ring
    rw [heq, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Entrywise complex conjugation of `|f_\nu\rangle` negates the momentum sector:
`(|f_\nu\rangle)^* = |f_{-\nu \bmod t}\rangle`. -/
theorem star_orbitBasisState (t : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) (ν : Fin t) :
    star (orbitBasisState t f ν) = orbitBasisState t f (-ν) := by
  have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  rw [orbitBasisState_def, orbitBasisState_def]
  dsimp only
  ext σ
  simp only [Pi.star_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, star_mul', star_sum]
  have hsqrt : star ((Real.sqrt (twoSitePeriod t f : ℝ) : ℂ)⁻¹) =
      (Real.sqrt (twoSitePeriod t f : ℝ) : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  rw [hsqrt]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [siteShift_two_mul_pow_mulVec_single, rootPow_conj_eq]
  congr 1
  by_cases hσ : σ = twoShiftState t r.1 f <;> simp [hσ]

/-! ### 3. Orthonormality, Momentum Eigenvectors, and Sector Completeness -/

private lemma star_piSingle_dotProduct_piSingle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) :
    star (Pi.single a (1 : ℂ)) ⬝ᵥ Pi.single b (1 : ℂ) = if a = b then 1 else 0 := by
  rw [dotProduct, Finset.sum_eq_single a]
  · by_cases hab : a = b <;> simp [hab]
  · intro x _ hxa; simp [Pi.single_eq_of_ne hxa]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma star_orbitBasisState_dotProduct_same_orbit (t : ℕ) [NeZero t]
    (f : Fin (2 * t) → Fin 2) (ν ν' : Fin t) :
    star (orbitBasisState t f ν) ⬝ᵥ orbitBasisState t f ν' =
      (twoSitePeriod t f : ℂ)⁻¹ *
        ∑ r : Fin (twoSitePeriod t f),
          Complex.exp (2 * Real.pi * I * (r.1 : ℂ) * (((ν'.1 : ℤ) - (ν.1 : ℤ) : ℤ) : ℂ) /
            (t : ℂ)) := by
  have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  rw [orbitBasisState_def, orbitBasisState_def]
  dsimp only
  simp_rw [siteShift_two_mul_pow_mulVec_single]
  have hLnonneg : (0 : ℝ) ≤ (twoSitePeriod t f : ℝ) := Nat.cast_nonneg _
  have hsqrt : star ((Real.sqrt (twoSitePeriod t f : ℝ) : ℂ)⁻¹) *
      (Real.sqrt (twoSitePeriod t f : ℝ) : ℂ)⁻¹ = (twoSitePeriod t f : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hLnonneg, Complex.ofReal_natCast]
  rw [dotProduct_smul, smul_eq_mul, star_smul, smul_dotProduct, smul_eq_mul, ← mul_assoc,
    mul_comm _ (star _), hsqrt]
  congr 1
  simp only [star_sum, star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hconj : star (Complex.exp (2 * Real.pi * I * (r.1 : ℂ) * (ν.1 : ℂ) / (t : ℂ))) =
      Complex.exp (-2 * Real.pi * I * (r.1 : ℂ) * (ν.1 : ℂ) / (t : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  rw [Finset.sum_eq_single r]
  · rw [star_piSingle_dotProduct_piSingle]
    simp only [↓reduceIte, mul_one]
    rw [mul_comm _ (star _), hconj, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · intro p _ hpr
    have hne : twoShiftState t p.1 f ≠ twoShiftState t r.1 f := fun heq ↦
      hpr ((twoShiftState_injOn_fin t f p r).mp heq)
    simp [hne]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem star_orbitBasisState_dotProduct_self (t : ℕ) [NeZero t]
    (f : Fin (2 * t) → Fin 2) (ν : Fin t) :
    star (orbitBasisState t f ν) ⬝ᵥ orbitBasisState t f ν = 1 := by
  rw [star_orbitBasisState_dotProduct_same_orbit]
  have hL : (twoSitePeriod t f : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (twoSitePeriod_pos t f).ne'
  simp [inv_mul_cancel₀ hL]

theorem star_orbitBasisState_dotProduct_orthonormal (t : ℕ) [NeZero t]
    (f : Fin (2 * t) → Fin 2) {ν ν' : Fin t}
    (hν : (t : ℤ) ∣ (ν.1 : ℤ) * (twoSitePeriod t f : ℤ))
    (hν' : (t : ℤ) ∣ (ν'.1 : ℤ) * (twoSitePeriod t f : ℤ)) :
    star (orbitBasisState t f ν) ⬝ᵥ orbitBasisState t f ν' = if ν = ν' then 1 else 0 := by
  by_cases heq : ν = ν'
  · subst heq; simp [star_orbitBasisState_dotProduct_self]
  · simp only [heq, ↓reduceIte]
    rw [star_orbitBasisState_dotProduct_same_orbit]
    have ht : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
    set z : ℂ := Complex.exp (2 * Real.pi * I * (((ν'.1 : ℤ) - (ν.1 : ℤ) : ℤ) : ℂ) / (t : ℂ))
    have hz_pow : ∀ r : ℕ,
        Complex.exp (2 * Real.pi * I * (r : ℂ) * (((ν'.1 : ℤ) - (ν.1 : ℤ) : ℤ) : ℂ) / (t : ℂ)) =
          z ^ r := fun r ↦ by
      dsimp [z]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have hzL : z ^ twoSitePeriod t f = 1 := by
      dsimp [z]
      rw [← Complex.exp_nat_mul]
      rcases dvd_sub hν' hν with ⟨m, hm⟩
      have hm' : ((twoSitePeriod t f : ℕ) : ℂ) *
          (2 * (Real.pi : ℂ) * I * (((ν'.1 : ℤ) - (ν.1 : ℤ) : ℤ) : ℂ) / (t : ℂ)) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * I) := by
        have hmC : (((ν'.1 : ℤ) - (ν.1 : ℤ) : ℤ) : ℂ) * (twoSitePeriod t f : ℂ) =
            (t : ℂ) * (m : ℂ) := by
          exact_mod_cast (by
            linarith [sub_mul (ν'.1 : ℤ) ν.1 (twoSitePeriod t f : ℤ)] :
            ((ν'.1 : ℤ) - (ν.1 : ℤ)) * (twoSitePeriod t f : ℤ) = (t : ℤ) * m)
        calc ((twoSitePeriod t f : ℕ) : ℂ) *
              (2 * (Real.pi : ℂ) * I * (((ν'.1 : ℤ) - (ν.1 : ℤ) : ℤ) : ℂ) / (t : ℂ))
            = 2 * (Real.pi : ℂ) * I *
                ((((ν'.1 : ℤ) - (ν.1 : ℤ) : ℤ) : ℂ) * (twoSitePeriod t f : ℂ)) / (t : ℂ) := by ring
          _ = 2 * (Real.pi : ℂ) * I * ((t : ℂ) * (m : ℂ)) / (t : ℂ) := by rw [hmC]
          _ = (m : ℂ) * (2 * (Real.pi : ℂ) * I) := by field_simp [ht]
      rw [hm', Complex.exp_int_mul_two_pi_mul_I]
    have hzne : z ≠ 1 := by
      intro hz1
      dsimp [z] at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨k, hk⟩
      have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk1 : (((ν'.1 : ℤ) - (ν.1 : ℤ) : ℤ) : ℂ) / (t : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc 2 * (Real.pi : ℂ) * I * ((((ν'.1 : ℤ) - (ν.1 : ℤ) : ℤ) : ℂ) / (t : ℂ))
            = 2 * (Real.pi : ℂ) * I * (((ν'.1 : ℤ) - (ν.1 : ℤ) : ℤ) : ℂ) / (t : ℂ) := by ring
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * I) := hk
          _ = 2 * (Real.pi : ℂ) * I * (k : ℂ) := by ring
      have hint : (ν'.1 : ℤ) - (ν.1 : ℤ) = (t : ℤ) * k := by
        apply Int.cast_injective (α := ℂ)
        calc ((((ν'.1 : ℤ) - (ν.1 : ℤ) : ℤ) : ℂ))
            = ((((ν'.1 : ℤ) - (ν.1 : ℤ) : ℤ) : ℂ) / (t : ℂ)) * (t : ℂ) := by field_simp [ht]
          _ = (k : ℂ) * (t : ℂ) := by rw [hk1]
          _ = ((t * k : ℤ) : ℂ) := by push_cast; ring
      have hk0 : k = 0 := by
        have h1 : (-(t : ℤ)) < (ν'.1 : ℤ) - (ν.1 : ℤ) := by omega
        have h2 : (ν'.1 : ℤ) - (ν.1 : ℤ) < (t : ℤ) := by omega
        nlinarith [show (0 : ℤ) < t from by exact_mod_cast NeZero.pos t]
      subst hk0
      exact heq (Fin.ext (by omega))
    have hsum : ∑ r : Fin (twoSitePeriod t f),
        Complex.exp (2 * Real.pi * I * (r.1 : ℂ) * (((ν'.1 : ℤ) - (ν.1 : ℤ) : ℤ) : ℂ) / (t : ℂ)) =
        0 := by
      simp_rw [hz_pow, Fin.sum_univ_eq_sum_range]
      have hgeom := geom_sum_mul z (twoSitePeriod t f)
      rw [hzL, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hzne)
    rw [hsum, mul_zero]

theorem star_orbitBasisState_dotProduct_of_not_equiv (t : ℕ) [NeZero t]
    {m f : Fin (2 * t) → Fin 2} (hne : ¬ twoShiftEquiv t m f) (ν ν' : Fin t) :
    star (orbitBasisState t m ν) ⬝ᵥ orbitBasisState t f ν' = 0 := by
  have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  rw [orbitBasisState_def, orbitBasisState_def]
  dsimp only
  simp_rw [siteShift_two_mul_pow_mulVec_single]
  simp only [star_smul, dotProduct_smul, smul_dotProduct, star_sum, sum_dotProduct, dotProduct_sum,
    smul_eq_mul]
  have hzero : ∀ p : Fin (twoSitePeriod t m), ∀ r : Fin (twoSitePeriod t f),
      twoShiftState t p.1 m ≠ twoShiftState t r.1 f := by
    intro p r heq
    apply hne
    rcases (twoShiftEquiv_equivalence t).symm
        (show twoShiftEquiv t (twoShiftState t p.1 m) m from ⟨p.1, rfl⟩) with ⟨s, hs⟩
    refine ⟨s + r.1, ?_⟩
    rw [hs, heq, twoShiftState_add]
  have hdot0 : ∀ (p : Fin (twoSitePeriod t m)) (r : Fin (twoSitePeriod t f)),
      star (Pi.single (twoShiftState t p.1 m) (1 : ℂ)) ⬝ᵥ
        Pi.single (twoShiftState t r.1 f) (1 : ℂ) = 0 := fun p r ↦ by
    rw [star_piSingle_dotProduct_piSingle, ite_eq_right_iff]
    intro h; exact absurd h (hzero p r)
  simp only [hdot0, mul_zero, Finset.sum_const_zero]

/-- Two-site shift eigenvalue of `|f_\nu\rangle` when `t \mid \nu L_f`:
`\Pi_{2t}^2 |f_\nu\rangle = e^{-2\pi i \nu / t} |f_\nu\rangle`. -/
theorem siteShift_sq_mulVec_orbitBasisState (t : ℕ) [NeZero t]
    (f : Fin (2 * t) → Fin 2) (ν : Fin t)
    (hν : (t : ℤ) ∣ (ν.1 : ℤ) * (twoSitePeriod t f : ℤ)) :
    let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
    siteShift (2 * t) ^ 2 *ᵥ orbitBasisState t f ν =
      Complex.exp (-2 * Real.pi * I * (ν.1 : ℂ) / (t : ℂ)) • orbitBasisState t f ν := by
  dsimp only
  have ht : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  let L := twoSitePeriod t f
  have hLpos : 0 < L := twoSitePeriod_pos t f
  have : NeZero L := ⟨hLpos.ne'⟩
  rw [orbitBasisState_def, Matrix.mulVec_smul, Matrix.mulVec_sum]
  rw [smul_comm]
  congr 1
  simp_rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add]
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (1 : Fin L)) _ _ fun r ↦ ?_
  have hadd : (Equiv.addRight (1 : Fin L)) r = r + 1 := rfl
  rw [hadd, show 2 + 2 * r.1 = 2 * (r.1 + 1) by ring, siteShift_two_mul_pow_mulVec_single,
    siteShift_two_mul_pow_mulVec_single]
  have hmod : twoShiftState t (r.1 + 1) f = twoShiftState t (r + 1 : Fin L).1 f := by
    rw [Fin.val_add, Fin.val_one' L]
    by_cases hL1 : L = 1
    · have hr0 : r.1 = 0 := by omega
      have hmod0 : (r.1 + 1 % L) % L = 0 := by simp [hL1, hr0]
      rw [hmod0, twoShiftState_zero, hr0, zero_add]
      simpa [L, hL1] using twoShiftState_twoSitePeriod t f
    · rw [Nat.mod_eq_of_lt (by omega : 1 < L), twoShiftState_mod_twoSitePeriod]
  rw [hmod, smul_smul, ← Complex.exp_add]
  congr 1
  have hval : ((r + 1 : Fin L).1 : ℤ) = (r.1 : ℤ) + 1 - if r.1 + 1 < L then 0 else (L : ℤ) := by
    rw [Fin.val_add, Fin.val_one' L]
    by_cases hL1 : L = 1
    · have hr0 : r.1 = 0 := by omega
      have hlt : ¬ r.1 + 1 < L := by omega
      simp [hr0, hL1]
    · rw [Nat.mod_eq_of_lt (by omega : 1 < L)]
      by_cases hlt : r.1 + 1 < L
      · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt]; omega
      · have heq : r.1 + 1 = L := by have := r.2; omega
        simp only [hlt, ↓reduceIte]; rw [heq, Nat.mod_self]; simp; omega
  by_cases hlt : r.1 + 1 < L
  · have hcast : ((r + 1 : Fin L).1 : ℂ) = (r.1 : ℂ) + 1 := by
      have hi : ((r + 1 : Fin L).1 : ℤ) = (r.1 : ℤ) + 1 := by simp [hval, hlt]
      exact_mod_cast hi
    rw [hcast]
    congr 1
    ring
  · have hcast : ((r + 1 : Fin L).1 : ℂ) = (r.1 : ℂ) + 1 - (L : ℂ) := by
      have hi : ((r + 1 : Fin L).1 : ℤ) = (r.1 : ℤ) + 1 - (L : ℤ) := by simp [hval, hlt]
      exact_mod_cast hi
    rcases hν with ⟨m, hm⟩
    have hmC : (L : ℂ) * (ν.1 : ℂ) = (t : ℂ) * (m : ℂ) := by
      exact_mod_cast (by linarith : (L : ℤ) * (ν.1 : ℤ) = (t : ℤ) * m)
    have hexp :
        2 * (Real.pi : ℂ) * I * (r.1 : ℂ) * (ν.1 : ℂ) / (t : ℂ) =
          -2 * (Real.pi : ℂ) * I * (ν.1 : ℂ) / (t : ℂ) +
            2 * (Real.pi : ℂ) * I * ((r + 1 : Fin L).1 : ℂ) * (ν.1 : ℂ) / (t : ℂ) +
            (m : ℂ) * (2 * (Real.pi : ℂ) * I) := by
      rw [hcast]
      calc 2 * (Real.pi : ℂ) * I * (r.1 : ℂ) * (ν.1 : ℂ) / (t : ℂ)
          = -2 * (Real.pi : ℂ) * I * (ν.1 : ℂ) / (t : ℂ) +
              2 * (Real.pi : ℂ) * I * ((r.1 : ℂ) + 1 - (L : ℂ)) * (ν.1 : ℂ) / (t : ℂ) +
              2 * (Real.pi : ℂ) * I * ((L : ℂ) * (ν.1 : ℂ)) / (t : ℂ) := by ring
        _ = -2 * (Real.pi : ℂ) * I * (ν.1 : ℂ) / (t : ℂ) +
              2 * (Real.pi : ℂ) * I * ((r.1 : ℂ) + 1 - (L : ℂ)) * (ν.1 : ℂ) / (t : ℂ) +
              2 * (Real.pi : ℂ) * I * ((t : ℂ) * (m : ℂ)) / (t : ℂ) := by rw [hmC]
        _ = _ := by field_simp [ht]
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Momentum-sector projector eigenvalue on `|f_{\nu'}\rangle` (`Y^{(\nu)} |f_{\nu'}\rangle =
\delta_{\nu,\nu'} |f_{\nu'}\rangle`) when `t \mid \nu' L_f`. -/
theorem doubleMomentumProj_mulVec_orbitBasisState (t : ℕ) [NeZero t]
    (f : Fin (2 * t) → Fin 2) (ν ν' : Fin t)
    (hν' : (t : ℤ) ∣ (ν'.1 : ℤ) * (twoSitePeriod t f : ℤ)) :
    doubleMomentumProj t ν *ᵥ orbitBasisState t f ν' =
      if ν = ν' then orbitBasisState t f ν' else 0 := by
  have hne : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  have hpow : ∀ τ : ℕ, siteShift (2 * t) ^ (2 * τ) *ᵥ orbitBasisState t f ν' =
      Complex.exp (-2 * Real.pi * I * (ν'.1 : ℂ) / (t : ℂ)) ^ τ • orbitBasisState t f ν' := by
    intro τ
    induction τ with
    | zero => simp
    | succ τ ih =>
      rw [mul_add, mul_one, add_comm (2 * τ) 2, pow_add, ← Matrix.mulVec_mulVec, ih,
        Matrix.mulVec_smul, siteShift_sq_mulVec_orbitBasisState t f ν' hν', smul_smul,
        ← pow_succ]
  rw [doubleMomentumProj_def]
  dsimp only
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec, hpow, smul_smul, ← Finset.sum_smul]
  have ht : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  set w : ℂ := Complex.exp (2 * Real.pi * I * (((ν.1 : ℤ) - (ν'.1 : ℤ) : ℤ) : ℂ) / (t : ℂ))
  have hterm : ∀ τ : Fin t,
      Complex.exp (2 * Real.pi * I * ((τ.1 : ℂ) * (ν.1 : ℂ) / (t : ℂ))) *
        Complex.exp (-2 * Real.pi * I * (ν'.1 : ℂ) / (t : ℂ)) ^ τ.1 = w ^ τ.1 := fun τ ↦ by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  by_cases heq : ν = ν'
  · subst heq
    have hw : w = 1 := by simp [w]
    simp_rw [hw, one_pow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      smul_smul, inv_mul_cancel₀ ht, one_smul, ite_true]
  · have hw_pow : w ^ t = 1 := by
      dsimp [w]
      rw [← Complex.exp_nat_mul]
      have harg : (t : ℂ) * (2 * (Real.pi : ℂ) * I *
          ((((ν.1 : ℤ) - (ν'.1 : ℤ) : ℤ) : ℂ) / (t : ℂ))) =
          ((((ν.1 : ℤ) - (ν'.1 : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I)) := by
        field_simp [ht]
      have harg' : (t : ℂ) * (2 * (Real.pi : ℂ) * I *
          (((ν.1 : ℤ) - (ν'.1 : ℤ) : ℤ) : ℂ) / (t : ℂ)) =
          (((ν.1 : ℤ) - (ν'.1 : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
        simpa [mul_div_assoc] using harg
      rw [harg', Complex.exp_int_mul_two_pi_mul_I]
    have hw_ne : w ≠ 1 := by
      intro hw1
      dsimp [w] at hw1
      rw [Complex.exp_eq_one_iff] at hw1
      rcases hw1 with ⟨k, hk⟩
      have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk1 : (((ν.1 : ℤ) - (ν'.1 : ℤ) : ℤ) : ℂ) / (t : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc 2 * (Real.pi : ℂ) * I * ((((ν.1 : ℤ) - (ν'.1 : ℤ) : ℤ) : ℂ) / (t : ℂ))
            = 2 * (Real.pi : ℂ) * I * (((ν.1 : ℤ) - (ν'.1 : ℤ) : ℤ) : ℂ) / (t : ℂ) := by ring
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * I) := hk
          _ = 2 * (Real.pi : ℂ) * I * (k : ℂ) := by ring
      have hint : (ν.1 : ℤ) - (ν'.1 : ℤ) = (t : ℤ) * k := by
        apply Int.cast_injective (α := ℂ)
        calc (((ν.1 : ℤ) - (ν'.1 : ℤ) : ℤ) : ℂ)
            = ((((ν.1 : ℤ) - (ν'.1 : ℤ) : ℤ) : ℂ) / (t : ℂ)) * (t : ℂ) := by field_simp [ht]
          _ = (k : ℂ) * (t : ℂ) := by rw [hk1]
          _ = ((t * k : ℤ) : ℂ) := by push_cast; ring
      have hk0 : k = 0 := by
        have h1 : (-(t : ℤ)) < (ν.1 : ℤ) - (ν'.1 : ℤ) := by omega
        have h2 : (ν.1 : ℤ) - (ν'.1 : ℤ) < (t : ℤ) := by omega
        nlinarith [show (0 : ℤ) < t from by exact_mod_cast NeZero.pos t]
      subst hk0
      exact heq (Fin.ext (by omega))
    have hsum : ∑ τ : Fin t, w ^ τ.1 = 0 := by
      rw [Fin.sum_univ_eq_sum_range]
      have hgeom := geom_sum_mul w t
      rw [hw_pow, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw_ne)
    simp [heq, hsum]

/-- Projection of a computational basis state `|f\rangle` onto momentum sector `\nu`. -/
theorem doubleMomentumProj_mulVec_single (t : ℕ) [NeZero t]
    (f : Fin (2 * t) → Fin 2) (ν : Fin t) :
    doubleMomentumProj t ν *ᵥ Pi.single f (1 : ℂ) =
      if (t : ℤ) ∣ (ν.1 : ℤ) * (twoSitePeriod t f : ℤ) then
        ((Real.sqrt (twoSitePeriod t f : ℝ) : ℂ)⁻¹) • orbitBasisState t f ν
      else 0 := by
  have hne : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  let L := twoSitePeriod t f
  have hLpos : 0 < L := twoSitePeriod_pos t f
  have hdvdL : L ∣ t := twoSitePeriod_dvd_t t f
  let q := t / L
  have hqL : L * q = t := Nat.mul_div_cancel' hdvdL
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · rw [h0, mul_zero] at hqL
      exact absurd hqL.symm (NeZero.ne t)
    · exact hpos
  let e : (Fin L × Fin q) ≃ Fin t :=
    { toFun := fun p ↦ ⟨p.2.1 * L + p.1.1, by nlinarith [p.1.2, p.2.2]⟩
      invFun := fun τ ↦ (⟨τ.1 % L, Nat.mod_lt _ hLpos⟩,
        ⟨τ.1 / L, Nat.div_lt_iff_lt_mul hLpos |>.mpr (by rw [mul_comm, hqL]; exact τ.2)⟩)
      left_inv := fun ⟨r, m⟩ ↦ by
        ext
        · simp [mul_comm m.1 L, Nat.mod_eq_of_lt r.2]
        · have : (m.1 * L + r.1) / L = m.1 := by
            rw [mul_comm m.1 L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt r.2, add_zero]
          simp [this]
      right_inv := fun τ ↦ by
        ext
        dsimp only
        rw [mul_comm (τ.1 / L) L, Nat.div_add_mod] }
  rw [doubleMomentumProj_def]
  dsimp only
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec, siteShift_two_mul_pow_mulVec_single]
  have hsum_e :
      (∑ p : Fin L × Fin q,
        Complex.exp (2 * Real.pi * I * (((p.2.1 * L + p.1.1 : ℕ) : ℂ) * (ν.1 : ℂ) / (t : ℂ))) •
          Pi.single (twoShiftState t (p.2.1 * L + p.1.1) f) (1 : ℂ)) =
      ∑ τ : Fin t,
        Complex.exp (2 * Real.pi * I * ((τ.1 : ℂ) * (ν.1 : ℂ) / (t : ℂ))) •
          Pi.single (twoShiftState t τ.1 f) (1 : ℂ) :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [← hsum_e, Fintype.sum_prod_type]
  have hinner : ∀ r : Fin L,
      (∑ m : Fin q,
        Complex.exp (2 * Real.pi * I * (((m.1 * L + r.1 : ℕ) : ℂ) * (ν.1 : ℂ) / (t : ℂ))) •
          Pi.single (twoShiftState t (m.1 * L + r.1) f) (1 : ℂ)) =
      (∑ m : Fin q, Complex.exp (2 * Real.pi * I * (L : ℂ) * (ν.1 : ℂ) / (t : ℂ)) ^ m.1) •
        (Complex.exp (2 * Real.pi * I * (r.1 : ℂ) * (ν.1 : ℂ) / (t : ℂ)) •
          Pi.single (twoShiftState t r.1 f) (1 : ℂ)) := fun r ↦ by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hshift : twoShiftState t (m.1 * L + r.1) f = twoShiftState t r.1 f := by
      rw [add_comm, ← twoShiftState_add, twoShiftState_mul_twoSitePeriod]
    rw [hshift, smul_smul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  dsimp only
  rw [Finset.sum_congr rfl fun r _ ↦ hinner r]
  rw [Finset.smul_sum]
  simp_rw [smul_smul]
  have ht : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  set z : ℂ := Complex.exp (2 * Real.pi * I * (L : ℂ) * (ν.1 : ℂ) / (t : ℂ))
  by_cases hd : (t : ℤ) ∣ (ν.1 : ℤ) * (L : ℤ)
  · have hd' : (t : ℤ) ∣ (ν.1 : ℤ) * (twoSitePeriod t f : ℤ) := hd
    simp only [hd', ↓reduceIte]
    have hz1 : z = 1 := by
      rcases hd with ⟨k, hk⟩
      have hkC : (L : ℂ) * (ν.1 : ℂ) = (k : ℂ) * (t : ℂ) := by
        exact_mod_cast (by linarith : (L : ℤ) * (ν.1 : ℤ) = k * (t : ℤ))
      dsimp [z]
      have harg : 2 * (Real.pi : ℂ) * I * (L : ℂ) * (ν.1 : ℂ) / (t : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * I) := by
        rw [mul_assoc (2 * (Real.pi : ℂ) * I), hkC]
        field_simp [ht]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hmsum : ∑ m : Fin q, z ^ m.1 = (q : ℂ) := by simp [hz1]
    simp_rw [hmsum]
    rw [show (∑ r : Fin L, ((t : ℂ)⁻¹ * ((q : ℂ) * Complex.exp (2 * Real.pi * I * (r.1 : ℂ) *
        (ν.1 : ℂ) / (t : ℂ)))) • Pi.single (twoShiftState t r.1 f) (1 : ℂ)) =
        ((t : ℂ)⁻¹ * (q : ℂ)) • ∑ r : Fin L, Complex.exp (2 * Real.pi * I * (r.1 : ℂ) *
          (ν.1 : ℂ) / (t : ℂ)) • Pi.single (twoShiftState t r.1 f) (1 : ℂ) from by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by
        rw [smul_smul]; congr 1; ring]
    rw [orbitBasisState_def]
    dsimp only
    simp_rw [siteShift_two_mul_pow_mulVec_single]
    rw [smul_smul]
    congr 1
    have hsqrt : (Real.sqrt (L : ℝ) : ℂ)⁻¹ * (Real.sqrt (L : ℝ) : ℂ)⁻¹ = (L : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
        Complex.ofReal_natCast]
    rw [hsqrt]
    have hqL_C : (t : ℂ) = (L : ℂ) * (q : ℂ) := by exact_mod_cast hqL.symm
    have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hLpos.ne'
    rw [hqL_C]
    field_simp [hLne, show (q : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hqpos.ne']
  · have hd' : ¬ (t : ℤ) ∣ (ν.1 : ℤ) * (twoSitePeriod t f : ℤ) := hd
    simp only [hd', ↓reduceIte]
    have hzq : z ^ q = 1 := by
      dsimp [z]
      rw [← Complex.exp_nat_mul]
      have harg : (q : ℂ) * (2 * (Real.pi : ℂ) * I * (L : ℂ) * (ν.1 : ℂ) / (t : ℂ)) =
          (ν.1 : ℂ) * (2 * (Real.pi : ℂ) * I) := by
        have hqL_C : (L : ℂ) * (q : ℂ) = (t : ℂ) := by exact_mod_cast hqL
        calc (q : ℂ) * (2 * (Real.pi : ℂ) * I * (L : ℂ) * (ν.1 : ℂ) / (t : ℂ))
            = 2 * (Real.pi : ℂ) * I * ((L : ℂ) * (q : ℂ)) * (ν.1 : ℂ) / (t : ℂ) := by ring
          _ = 2 * (Real.pi : ℂ) * I * (t : ℂ) * (ν.1 : ℂ) / (t : ℂ) := by rw [hqL_C]
          _ = (ν.1 : ℂ) * (2 * (Real.pi : ℂ) * I) := by field_simp [ht]
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    have hzne : z ≠ 1 := by
      intro hz1
      dsimp [z] at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨k, hk⟩
      have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk1 : (L : ℂ) * (ν.1 : ℂ) / (t : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc 2 * (Real.pi : ℂ) * I * ((L : ℂ) * (ν.1 : ℂ) / (t : ℂ))
            = 2 * (Real.pi : ℂ) * I * (L : ℂ) * (ν.1 : ℂ) / (t : ℂ) := by ring
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * I) := hk
          _ = 2 * (Real.pi : ℂ) * I * (k : ℂ) := by ring
      have hint : (ν.1 : ℤ) * (L : ℤ) = (t : ℤ) * k := by
        apply Int.cast_injective (α := ℂ)
        calc (((ν.1 : ℤ) * (L : ℤ) : ℤ) : ℂ)
            = (L : ℂ) * (ν.1 : ℂ) := by push_cast; ring
          _ = ((L : ℂ) * (ν.1 : ℂ) / (t : ℂ)) * (t : ℂ) := by field_simp [ht]
          _ = (k : ℂ) * (t : ℂ) := by rw [hk1]
          _ = ((t * k : ℤ) : ℂ) := by push_cast; ring
      exact hd ⟨k, hint⟩
    have hmsum : ∑ m : Fin q, z ^ m.1 = 0 := by
      rw [Fin.sum_univ_eq_sum_range]
      have hgeom := geom_sum_mul z q
      rw [hzq, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hzne)
    simp [hmsum]

/-- Any vector `ψ` in the `Y^{(\nu)}` sector (`doubleMomentumProj t ν *ᵥ ψ = ψ`) expands
uniquely in the orthonormal orbit basis `{|f_\nu\rangle | f ∈ sectorOrbitReps t ν}`. -/
theorem eq_sum_orbitBasisState_of_doubleMomentumProj (t : ℕ) [NeZero t] (ν : Fin t)
    {ψ : (Fin (2 * t) → Fin 2) → ℂ} (hψ : doubleMomentumProj t ν *ᵥ ψ = ψ) :
    ψ = ∑ f ∈ sectorOrbitReps t ν,
      (star (orbitBasisState t f ν) ⬝ᵥ ψ) • orbitBasisState t f ν := by
  have hne : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  have hsingle_exp : ∀ σ : Fin (2 * t) → Fin 2,
      doubleMomentumProj t ν *ᵥ Pi.single σ (1 : ℂ) =
        ∑ f ∈ sectorOrbitReps t ν,
          (star (orbitBasisState t f ν) ⬝ᵥ Pi.single σ (1 : ℂ)) • orbitBasisState t f ν := by
    intro σ
    let rep := orbitRep t σ
    have hrep_eq : twoShiftEquiv t σ rep := orbitRep_equiv t σ
    rcases hrep_eq with ⟨k, hk⟩
    have hPi : Pi.single σ (1 : ℂ) = siteShift (2 * t) ^ (2 * k) *ᵥ Pi.single rep (1 : ℂ) := by
      rw [hk, siteShift_two_mul_pow_mulVec_single]
    have hcomm : Commute (doubleMomentumProj t ν) (siteShift (2 * t) ^ (2 * k)) := by
      rw [doubleMomentumProj_def]
      dsimp only
      refine Commute.smul_left (Commute.sum_left _ _ _ fun τ _ ↦ Commute.smul_left ?_ _) _
      rw [Commute, SemiconjBy, ← pow_add, ← pow_add, add_comm]
    have hLHS : doubleMomentumProj t ν *ᵥ Pi.single σ (1 : ℂ) =
        siteShift (2 * t) ^ (2 * k) *ᵥ (doubleMomentumProj t ν *ᵥ Pi.single rep (1 : ℂ)) := by
      rw [hPi, Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec]
    have hper : twoSitePeriod t rep = twoSitePeriod t σ :=
      (twoSitePeriod_eq_of_twoShiftEquiv t (orbitRep_equiv t σ)).symm
    have hdot_other : ∀ f ∈ sectorOrbitReps t ν, f ≠ rep →
        star (orbitBasisState t f ν) ⬝ᵥ Pi.single σ (1 : ℂ) = 0 := by
      intro f hf hne_f
      have hf_orb : f ∈ orbitReps t := ((mem_sectorOrbitReps_iff t ν f).mp hf).1
      have hnot_eq : ¬ twoShiftEquiv t f rep :=
        not_twoShiftEquiv_of_mem_orbitReps_ne t hf_orb (orbitRep_mem_orbitReps t σ) hne_f
      have hnot_σ : ¬ twoShiftEquiv t f σ := fun h ↦
        hnot_eq ((twoShiftEquiv_equivalence t).trans h (orbitRep_equiv t σ))
      rw [orbitBasisState_def]
      dsimp only
      simp_rw [siteShift_two_mul_pow_mulVec_single]
      simp only [star_smul, smul_dotProduct, star_sum, sum_dotProduct, smul_eq_mul]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p _ ↦ ?_)
      have hne_p : twoShiftState t p.1 f ≠ σ := fun heq ↦ by
        apply hnot_σ
        rcases (twoShiftEquiv_equivalence t).symm ⟨p.1, heq.symm⟩ with ⟨s, hs⟩
        exact ⟨s, hs⟩
      rw [star_piSingle_dotProduct_piSingle,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne_p), mul_zero]
    rw [hLHS, doubleMomentumProj_mulVec_single]
    by_cases hvalid : (t : ℤ) ∣ (ν.1 : ℤ) * (twoSitePeriod t rep : ℤ)
    · simp only [hvalid, ↓reduceIte]
      have hrep_mem : rep ∈ sectorOrbitReps t ν :=
        (mem_sectorOrbitReps_iff t ν rep).mpr ⟨orbitRep_mem_orbitReps t σ, hvalid⟩
      rw [Finset.sum_eq_single rep (fun f hf hne_f ↦ by simp [hdot_other f hf hne_f])
        (fun h ↦ absurd hrep_mem h)]
      have hpow_eig_all : ∀ m : ℕ, siteShift (2 * t) ^ (2 * m) *ᵥ orbitBasisState t rep ν =
          Complex.exp (-2 * Real.pi * I * (ν.1 : ℂ) / (t : ℂ)) ^ m •
            orbitBasisState t rep ν := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [mul_add, mul_one, add_comm (2 * m) 2, pow_add, ← Matrix.mulVec_mulVec, ih,
            Matrix.mulVec_smul, siteShift_sq_mulVec_orbitBasisState t rep ν hvalid, smul_smul,
            ← pow_succ]
      have hpow_eig := hpow_eig_all k
      rw [Matrix.mulVec_smul, hpow_eig, smul_smul]
      congr 1
      have hdot_rep :
          star (orbitBasisState t rep ν) ⬝ᵥ Pi.single σ (1 : ℂ) =
            (Real.sqrt (twoSitePeriod t rep : ℝ) : ℂ)⁻¹ *
              Complex.exp (-2 * Real.pi * I * (ν.1 : ℂ) / (t : ℂ)) ^ k := by
        have hPi_rep : Pi.single σ (1 : ℂ) =
            siteShift (2 * t) ^ (2 * k) *ᵥ Pi.single rep (1 : ℂ) := hPi
        rw [hPi_rep]
        have hnorm_single :
            star (orbitBasisState t rep ν) ⬝ᵥ
                (siteShift (2 * t) ^ (2 * k) *ᵥ Pi.single rep (1 : ℂ)) =
              star ((siteShift (2 * t) ^ (2 * k))ᴴ *ᵥ orbitBasisState t rep ν) ⬝ᵥ
                Pi.single rep (1 : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
            star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            simp [mul_assoc, mul_left_comm]
        have hS_adj : (siteShift (2 * t) ^ (2 * k))ᴴ *ᵥ orbitBasisState t rep ν =
            Complex.exp (2 * Real.pi * I * (ν.1 : ℂ) / (t : ℂ)) ^ k •
              orbitBasisState t rep ν := by
          have hunit : siteShift (2 * t) ^ (2 * k) ∈
              Matrix.unitaryGroup (Fin (2 * t) → Fin 2) ℂ :=
            Submonoid.pow_mem _ (siteShift_mem_unitaryGroup (2 * t)) (2 * k)
          have hinv : (siteShift (2 * t) ^ (2 * k))ᴴ * siteShift (2 * t) ^ (2 * k) = 1 :=
            Matrix.mem_unitaryGroup_iff'.mp hunit
          have h1 := congrArg ((siteShift (2 * t) ^ (2 * k))ᴴ *ᵥ ·) hpow_eig
          rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
          have hz_conj :
              Complex.exp (-2 * Real.pi * I * (ν.1 : ℂ) / (t : ℂ)) *
                Complex.exp (2 * Real.pi * I * (ν.1 : ℂ) / (t : ℂ)) = 1 := by
            rw [← Complex.exp_add,
              show -2 * (Real.pi : ℂ) * I * (ν.1 : ℂ) / (t : ℂ) +
                2 * (Real.pi : ℂ) * I * (ν.1 : ℂ) / (t : ℂ) = 0 by ring,
              Complex.exp_zero]
          have hz_pow_conj :
              Complex.exp (-2 * Real.pi * I * (ν.1 : ℂ) / (t : ℂ)) ^ k *
                Complex.exp (2 * Real.pi * I * (ν.1 : ℂ) / (t : ℂ)) ^ k = 1 := by
            rw [← mul_pow, hz_conj, one_pow]
          have h2 := congrArg (Complex.exp (2 * Real.pi * I * (ν.1 : ℂ) / (t : ℂ)) ^ k • ·) h1
          rw [smul_smul, mul_comm _ (_ ^ k), hz_pow_conj, one_smul] at h2
          exact h2.symm
        rw [hnorm_single, hS_adj, star_smul, smul_dotProduct, smul_eq_mul]
        have hstar_pow :
            star (Complex.exp (2 * Real.pi * I * (ν.1 : ℂ) / (t : ℂ)) ^ k) =
              Complex.exp (-2 * Real.pi * I * (ν.1 : ℂ) / (t : ℂ)) ^ k := by
          rw [star_pow, Complex.star_def, ← Complex.exp_conj]
          congr 2
          simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]
        have hdot0 : star (orbitBasisState t rep ν) ⬝ᵥ Pi.single rep (1 : ℂ) =
            (Real.sqrt (twoSitePeriod t rep : ℝ) : ℂ)⁻¹ := by
          rw [orbitBasisState_def]
          dsimp only
          simp_rw [siteShift_two_mul_pow_mulVec_single]
          rw [star_smul, smul_dotProduct, smul_eq_mul,
            show star ((Real.sqrt (twoSitePeriod t rep : ℝ) : ℂ)⁻¹) =
              (Real.sqrt (twoSitePeriod t rep : ℝ) : ℂ)⁻¹ by
              rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]]
          have : NeZero (twoSitePeriod t rep) := ⟨(twoSitePeriod_pos t rep).ne'⟩
          have h0_mem : (0 : Fin (twoSitePeriod t rep)) ∈ Finset.univ := Finset.mem_univ _
          rw [star_sum, sum_dotProduct, Finset.sum_eq_single (0 : Fin (twoSitePeriod t rep))]
          · simp
          · intro r _ hr0
            have hne_r : twoShiftState t r.1 rep ≠ rep := fun heq ↦ by
              have h0 := (twoShiftState_injOn_fin t rep r 0).mp (by simpa using heq)
              exact hr0 h0
            simp [hne_r]
          · intro h; exact absurd h0_mem h
        rw [hstar_pow, hdot0, mul_comm]
      rw [hdot_rep, mul_comm]
    · simp only [hvalid, ↓reduceIte, Matrix.mulVec_zero]
      symm
      refine Finset.sum_eq_zero fun f hf ↦ ?_
      have hf_ne : f ≠ rep := fun h ↦ by
        subst h; exact hvalid ((mem_sectorOrbitReps_iff t ν rep).mp hf).2
      simp [hdot_other f hf hf_ne]
  have hψ_basis : ψ = ∑ σ : Fin (2 * t) → Fin 2, ψ σ • Pi.single σ (1 : ℂ) := by
    ext ρ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    simp
  conv_lhs => rw [← hψ]
  conv_lhs => rw [hψ_basis, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, hsingle_exp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  conv_rhs => rw [hψ_basis]
  simp_rw [dotProduct_sum, dotProduct_smul, smul_eq_mul]

/-! ### 4. Symmetry-Resolved Evaluation (`eq:Uopsi`, `eq:resolveU`, Eqs. 1737, 1751, 1761) -/

/-- Operator evaluation on a momentum-resolved state (`eq:Uopsi`, line 1725):
since `[\Pi_{2t}^{2r}, \tilde{\mathbb{U}}_o] = 0`, `\tilde{\mathbb{U}}_o |\psi_\nu\rangle`
commutes the brickwork operator inside the two-site shift sum. -/
theorem evenBrickLayer_mulVec_orbitExpansion (t : ℕ) [NeZero t]
    (G : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ν : Fin t)
    (S : Finset (Fin (2 * t) → Fin 2)) (c : (Fin (2 * t) → Fin 2) → ℂ) :
    let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
    let Uo := evenBrickLayer (fun _ : Fin t ↦ G)
    Uo *ᵥ (∑ f ∈ S, c f • orbitBasisState t f ν) =
      ∑ f ∈ S,
        (c f * (Real.sqrt (twoSitePeriod t f : ℝ) : ℂ)⁻¹) •
          ∑ r : Fin (twoSitePeriod t f),
            Complex.exp (2 * Real.pi * I * (r.1 : ℂ) * (ν.1 : ℂ) / (t : ℂ)) •
              (siteShift (2 * t) ^ (2 * r.1) *ᵥ (Uo *ᵥ Pi.single f (1 : ℂ))) := by
  dsimp only
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Matrix.mulVec_smul, orbitBasisState_def]
  dsimp only
  rw [Matrix.mulVec_smul, Matrix.mulVec_sum, smul_smul]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    ← (siteShift_two_mul_comm_evenBrickLayer t r.1 G).eq, ← Matrix.mulVec_mulVec]

/-- Symmetry-resolved matrix element formula (`eq:resolveU`, line 1733):
`\langle m_\nu | \tilde{\mathbb{U}}_o | f_\nu \rangle = \sum_{p=0}^{L_m-1} \sum_{r=0}^{L_f-1}
\frac{e^{2\pi i \nu (r - p) / t}}{\sqrt{L_m L_f}} \langle m | \Pi_{2t}^{2(r-p)}
\tilde{\mathbb{U}}_o | f \rangle`. -/
theorem orbitBasisState_evenBrickLayer_matrixElem (t : ℕ) [NeZero t]
    (G : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (m f : Fin (2 * t) → Fin 2) (ν : Fin t) :
    let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
    let Uo := evenBrickLayer (fun _ : Fin t ↦ G)
    star (orbitBasisState t m ν) ⬝ᵥ (Uo *ᵥ orbitBasisState t f ν) =
      (Real.sqrt ((twoSitePeriod t m : ℝ) * (twoSitePeriod t f : ℝ)) : ℂ)⁻¹ *
        ∑ p : Fin (twoSitePeriod t m), ∑ r : Fin (twoSitePeriod t f),
          Complex.exp (2 * Real.pi * I * ((((r.1 : ℤ) - (p.1 : ℤ) : ℤ) : ℂ) *
            (ν.1 : ℂ)) / (t : ℂ)) *
            (star (Pi.single m (1 : ℂ)) ⬝ᵥ
              (((siteShift (2 * t) ^ (2 * p.1))ᴴ * siteShift (2 * t) ^ (2 * r.1)) *ᵥ
                (Uo *ᵥ Pi.single f (1 : ℂ)))) := by
  dsimp only
  rw [orbitBasisState_def, orbitBasisState_def]
  dsimp only
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, star_smul, smul_dotProduct, smul_eq_mul,
    ← mul_assoc]
  have hsqrt :
      star ((Real.sqrt (twoSitePeriod t m : ℝ) : ℂ)⁻¹) *
          (Real.sqrt (twoSitePeriod t f : ℝ) : ℂ)⁻¹ =
        (Real.sqrt ((twoSitePeriod t m : ℝ) * (twoSitePeriod t f : ℝ)) : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (Nat.cast_nonneg _)]
  rw [mul_comm _ (star _), hsqrt]
  congr 1
  rw [star_sum, sum_dotProduct, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [star_smul, smul_dotProduct, smul_eq_mul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hconj : star (Complex.exp (2 * Real.pi * I * (p.1 : ℂ) * (ν.1 : ℂ) / (t : ℂ))) =
      Complex.exp (-2 * Real.pi * I * (p.1 : ℂ) * (ν.1 : ℂ) / (t : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  have hexp :
      star (Complex.exp (2 * Real.pi * I * (p.1 : ℂ) * (ν.1 : ℂ) / (t : ℂ))) *
          Complex.exp (2 * Real.pi * I * (r.1 : ℂ) * (ν.1 : ℂ) / (t : ℂ)) =
        Complex.exp (2 * Real.pi * I * ((((r.1 : ℤ) - (p.1 : ℤ) : ℤ) : ℂ) *
          (ν.1 : ℂ)) / (t : ℂ)) := by
    rw [hconj, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hinner :
      star (siteShift (2 * t) ^ (2 * p.1) *ᵥ Pi.single m (1 : ℂ)) ⬝ᵥ
          (evenBrickLayer (fun _ : Fin t ↦ G) *ᵥ
            (siteShift (2 * t) ^ (2 * r.1) *ᵥ Pi.single f (1 : ℂ))) =
        star (Pi.single m (1 : ℂ)) ⬝ᵥ
          (((siteShift (2 * t) ^ (2 * p.1))ᴴ * siteShift (2 * t) ^ (2 * r.1)) *ᵥ
            (evenBrickLayer (fun _ : Fin t ↦ G) *ᵥ Pi.single f (1 : ℂ))) := by
    have hcomm := (siteShift_two_mul_comm_evenBrickLayer t r.1 G).eq
    have hvec :
        star (siteShift (2 * t) ^ (2 * p.1) *ᵥ Pi.single m (1 : ℂ)) =
          star (Pi.single m (1 : ℂ)) ᵥ* (siteShift (2 * t) ^ (2 * p.1))ᴴ := by
      ext σ
      simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
        Matrix.conjTranspose_apply, star_sum, star_mul']
      exact Finset.sum_congr rfl fun τ _ ↦ mul_comm _ _
    rw [hvec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec (M := evenBrickLayer _)
      (N := siteShift (2 * t) ^ (2 * r.1)), ← hcomm, ← Matrix.mulVec_mulVec (M := siteShift _ ^ _),
      ← Matrix.mulVec_mulVec (M := (siteShift _ ^ _)ᴴ)]
  rw [hinner, ← hexp]
  ring

/-- Factorization of computational-basis brickwork matrix elements (corrected Eq. 1737,
indexing `j = 0, ..., t - 1` instead of `0..t`):
`\langle m | \tilde{\mathbb{U}}_o | f \rangle = \prod_{j=0}^{t-1} \langle m_{2j} m_{2j+1} |
\tilde{U}_o | f_{2j} f_{2j+1} \rangle`. -/
theorem computationalBasis_evenBrickLayer_matrixElem (t : ℕ)
    (G : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (m f : Fin (2 * t) → Fin 2) :
    star (Pi.single m (1 : ℂ)) ⬝ᵥ (evenBrickLayer (fun _ : Fin t ↦ G) *ᵥ Pi.single f (1 : ℂ)) =
      ∏ j : Fin t, G (m ⟨2 * j.1, by omega⟩, m ⟨2 * j.1 + 1, by omega⟩)
        (f ⟨2 * j.1, by omega⟩, f ⟨2 * j.1 + 1, by omega⟩) := by
  have h1 : evenBrickLayer (fun _ : Fin t ↦ G) *ᵥ Pi.single f (1 : ℂ) =
      fun σ ↦ evenBrickLayer (fun _ : Fin t ↦ G) σ f := by
    ext σ
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single f]
    · simp
    · intro x _ hx; simp [Pi.single_eq_of_ne hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, dotProduct, Finset.sum_eq_single m]
  · simp [evenBrickLayer_apply, pairEquiv_apply]
  · intro x _ hx; simp [Pi.single_eq_of_ne hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Symmetry-resolved block matrix `A^{(\nu)}_{m, f} = \langle m_\nu | A | f_\nu \rangle`
indexed by sector orbit representatives `sectorOrbitReps t ν` (Eq. 1741). -/
noncomputable def sectorResolvedMatrix (t : ℕ) [NeZero t]
    (A : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ) (ν : Fin t) :
    Matrix ↥(sectorOrbitReps t ν) ↥(sectorOrbitReps t ν) ℂ :=
  Matrix.of fun m f ↦ star (orbitBasisState t m.1 ν) ⬝ᵥ (A *ᵥ orbitBasisState t f.1 ν)

@[simp]
lemma sectorResolvedMatrix_apply (t : ℕ) [NeZero t]
    (A : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ) (ν : Fin t)
    (m f : ↥(sectorOrbitReps t ν)) :
    sectorResolvedMatrix t A ν m f =
      star (orbitBasisState t m.1 ν) ⬝ᵥ (A *ᵥ orbitBasisState t f.1 ν) := by rfl

/-- Tensor product of two vectors `x \otimes_r y` on the doubled time lattice. -/
def vecTensor {ι : Type*} (x y : ι → ℂ) : ι × ι → ℂ :=
  fun p ↦ x p.1 * y p.2

@[simp]
lemma vecTensor_apply {ι : Type*} (x y : ι → ℂ) (a b : ι) :
    vecTensor x y (a, b) = x a * y b := by rfl

private lemma kronecker_mulVec_vecTensor {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (x y : ι → ℂ) :
    (A ⊗ₖ B) *ᵥ vecTensor x y = vecTensor (A *ᵥ x) (B *ᵥ y) := by
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    vecTensor_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma comm_siteShift_sq_mulVec_sector {t : ℕ} [NeZero t]
    (A : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ)
    (hA : let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩; Commute (siteShift (2 * t) ^ 2) A)
    (ν : Fin t) (f : ↥(sectorOrbitReps t ν)) :
    A *ᵥ orbitBasisState t f.1 ν =
      ∑ m : ↥(sectorOrbitReps t ν),
        sectorResolvedMatrix t A ν m f • orbitBasisState t m.1 ν := by
  have hne : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  have hf_valid : (t : ℤ) ∣ (ν.1 : ℤ) * (twoSitePeriod t f.1 : ℤ) :=
    ((mem_sectorOrbitReps_iff t ν f.1).mp f.2).2
  have hcomm_proj : Commute (doubleMomentumProj t ν) A := by
    rw [doubleMomentumProj_def]
    dsimp only
    refine Commute.smul_left (Commute.sum_left _ _ _ fun τ _ ↦ Commute.smul_left ?_ _) _
    rw [pow_mul]
    exact Commute.pow_left hA τ.1
  have hproj : doubleMomentumProj t ν *ᵥ (A *ᵥ orbitBasisState t f.1 ν) =
      A *ᵥ orbitBasisState t f.1 ν := by
    rw [Matrix.mulVec_mulVec, hcomm_proj.eq, ← Matrix.mulVec_mulVec,
      doubleMomentumProj_mulVec_orbitBasisState t f.1 ν ν hf_valid]
    simp
  have hexp := eq_sum_orbitBasisState_of_doubleMomentumProj t ν hproj
  conv_lhs => rw [hexp]
  simpa [sectorResolvedMatrix_apply] using (Finset.sum_coe_sort (sectorOrbitReps t ν)
    (fun m ↦ (star (orbitBasisState t m ν) ⬝ᵥ (A *ᵥ orbitBasisState t f.1 ν)) •
      orbitBasisState t m ν)).symm

private lemma double_sum_bilinear_vecTensor {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M₁ : Matrix ι₁ ι₁ ℂ) (M₂ : Matrix ι₂ ι₂ ℂ) (C : Matrix ι₁ ι₂ ℂ)
    (u : ι₁ → κ → ℂ) (v : ι₂ → κ → ℂ) :
    (∑ f : ι₁, ∑ b : ι₂, C f b • vecTensor (∑ m : ι₁, M₁ m f • u m)
        (∑ n : ι₂, star (M₂ n b) • v n)) =
      ∑ m : ι₁, ∑ n : ι₂, ((M₁ * C * M₂ᴴ) m n) • vecTensor (u m) (v n) := by
  ext ⟨σ, ρ⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecTensor_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  trans ∑ f : ι₁, ∑ b : ι₂, ∑ m : ι₁, ∑ n : ι₂,
      C f b * (M₁ m f * u m σ * (star (M₂ n b) * v n ρ))
  · refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  trans ∑ m : ι₁, ∑ n : ι₂, ∑ b : ι₂, ∑ f : ι₁,
      C f b * (M₁ m f * u m σ * (star (M₂ n b) * v n ρ))
  · rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_comm
  · symm
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
    ring

/-- Sector-resolved update of a doubled operator `A \otimes A^*` commuting with `\Pi_{2t}^2`
(corrected Eq. 1751, showing `C \mapsto A^{(\nu)} C A^{(-\nu')\dagger}` rather than the source's
undefined index `l`). -/
theorem kronecker_conj_mulVec_sectorState (t : ℕ) [NeZero t]
    (A : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ)
    (hA : let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩; Commute (siteShift (2 * t) ^ 2) A)
    (ν ν' : Fin t)
    (C : Matrix ↥(sectorOrbitReps t ν) ↥(sectorOrbitReps t ν') ℂ) :
    (A ⊗ₖ conjMat A) *ᵥ
        (∑ f : ↥(sectorOrbitReps t ν), ∑ b : ↥(sectorOrbitReps t ν'),
          C f b • vecTensor (orbitBasisState t f.1 ν) (orbitBasisState t b.1 ν')) =
      ∑ m : ↥(sectorOrbitReps t ν), ∑ n : ↥(sectorOrbitReps t ν'),
        ((sectorResolvedMatrix t A ν * C *
          (Matrix.reindex (sectorNegEquiv t ν') (sectorNegEquiv t ν')
            (sectorResolvedMatrix t A (-ν')))ᴴ) m n) •
          vecTensor (orbitBasisState t m.1 ν) (orbitBasisState t n.1 ν') := by
  have hA_conj_star : ∀ b : ↥(sectorOrbitReps t ν'),
      conjMat A *ᵥ orbitBasisState t b.1 ν' =
        ∑ n : ↥(sectorOrbitReps t ν'),
          star (Matrix.reindex (sectorNegEquiv t ν') (sectorNegEquiv t ν')
            (sectorResolvedMatrix t A (-ν')) n b) • orbitBasisState t n.1 ν' := by
    intro b
    let b' : ↥(sectorOrbitReps t (-ν')) := (sectorNegEquiv t ν').symm b
    have hb_eq : b'.1 = b.1 := rfl
    have hneg : orbitBasisState t b.1 ν' = star (orbitBasisState t b'.1 (-ν')) := by
      rw [star_orbitBasisState, neg_neg, hb_eq]
    have hstar_conj : conjMat A *ᵥ orbitBasisState t b.1 ν' =
        star (A *ᵥ orbitBasisState t b'.1 (-ν')) := by
      rw [hneg]
      ext σ
      simp [conjMat_apply, Matrix.mulVec, dotProduct, star_sum, star_mul']
    rw [hstar_conj, comm_siteShift_sq_mulVec_sector A hA (-ν') b']
    rw [← Equiv.sum_comp (sectorNegEquiv t ν').symm]
    simp only [star_sum, star_smul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hn_eq : ((sectorNegEquiv t ν').symm n).1 = n.1 := rfl
    rw [star_orbitBasisState, neg_neg, hn_eq]
    congr 1
  rw [Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul, kronecker_mulVec_vecTensor,
    comm_siteShift_sq_mulVec_sector A hA ν, hA_conj_star]
  exact double_sum_bilinear_vecTensor (sectorResolvedMatrix t A ν)
    (Matrix.reindex (sectorNegEquiv t ν') (sectorNegEquiv t ν') (sectorResolvedMatrix t A (-ν')))
    C (fun m ↦ orbitBasisState t m.1 ν) (fun n ↦ orbitBasisState t n.1 ν')

/-- Specialization of corrected Eq. 1751 to a time-translation-invariant brickwork layer
`\tilde{\mathbb{U}}_o = evenBrickLayer (fun _ ↦ G)`. -/
theorem evenBrickLayer_kronecker_conj_mulVec_sectorState (t : ℕ) [NeZero t]
    (G : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ν ν' : Fin t)
    (C : Matrix ↥(sectorOrbitReps t ν) ↥(sectorOrbitReps t ν') ℂ) :
    let Uo := evenBrickLayer (fun _ : Fin t ↦ G)
    (Uo ⊗ₖ conjMat Uo) *ᵥ
        (∑ f : ↥(sectorOrbitReps t ν), ∑ b : ↥(sectorOrbitReps t ν'),
          C f b • vecTensor (orbitBasisState t f.1 ν) (orbitBasisState t b.1 ν')) =
      ∑ m : ↥(sectorOrbitReps t ν), ∑ n : ↥(sectorOrbitReps t ν'),
        ((sectorResolvedMatrix t Uo ν * C *
          (Matrix.reindex (sectorNegEquiv t ν') (sectorNegEquiv t ν')
            (sectorResolvedMatrix t Uo (-ν')))ᴴ) m n) •
          vecTensor (orbitBasisState t m.1 ν) (orbitBasisState t n.1 ν') := by
  exact kronecker_conj_mulVec_sectorState t (evenBrickLayer (fun _ : Fin t ↦ G))
    (siteShift_two_mul_comm_evenBrickLayer t 1 G) ν ν' C

private lemma evenSiteSum_twoShiftState (t r : ℕ) [NeZero t] (f : Fin (2 * t) → Fin 2) :
    (∑ m : Fin t, (twoShiftState t r f ⟨2 * m.1, by omega⟩ : ℕ)) =
      ∑ m : Fin t, (f ⟨2 * m.1, by omega⟩ : ℕ) := by
  have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  have hshift : ∀ m : Fin t,
      finShift (2 * t) ⟨2 * m.1, by omega⟩ (2 * r) =
        ⟨2 * (finShift t m r).1, by have := (finShift t m r).2; omega⟩ := fun m ↦ by
    ext
    simp only [finShift_val]
    rw [show 2 * m.1 + 2 * r = 2 * (m.1 + r) by ring, Nat.mul_mod_mul_left]
  refine Fintype.sum_equiv (Equiv.ofBijective (fun m : Fin t ↦ finShift t m r) ?_) _ _
    fun m ↦ ?_
  · have hinj : Function.Injective (fun m : Fin t ↦ finShift t m r) := fun m₁ m₂ heq ↦ by
      have h1 : (m₁.1 + r) % t = (m₂.1 + r) % t := by
        simpa [finShift_val] using congrArg Fin.val heq
      have hm1 := Nat.mod_eq_of_lt m₁.2
      have hm2 := Nat.mod_eq_of_lt m₂.2
      have hsub : (m₁.1 + r + (t - r % t)) % t = (m₂.1 + r + (t - r % t)) % t := by
        rw [Nat.add_mod, h1, ← Nat.add_mod]
      have hdiv := Nat.mod_add_div r t
      have hrlt : r % t < t := Nat.mod_lt _ (NeZero.pos t)
      have hm1' : m₁.1 + r + (t - r % t) = m₁.1 + (r / t + 1) * t := by
        have hmul : (r / t + 1) * t = t * (r / t) + t := by ring
        omega
      have hm2' : m₂.1 + r + (t - r % t) = m₂.1 + (r / t + 1) * t := by
        have hmul : (r / t + 1) * t = t * (r / t) + t := by ring
        omega
      rw [hm1', hm2', Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, hm1, hm2] at hsub
      exact Fin.ext hsub
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  · simp only [twoShiftState_def, hshift]; rfl

private lemma vecTensor_piSingle_eq {ι : Type*} [DecidableEq ι] (a b : ι) :
    vecTensor (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ)) = Pi.single (a, b) (1 : ℂ) := by
  ext ⟨x, y⟩
  by_cases hx : x = a <;> by_cases hy : y = b <;> simp [vecTensor_apply, hx, hy]

/-- Action of the `Z`-axis maximal-disorder projector `\mathcal{O}_0^{(3)}` on an orbit basis
tensor state `|f_\nu\rangle |b_{\nu'}\rangle` (Eq. 1761, lines 1761–1765):
`\mathcal{O}_0^{(3)} |f_\nu\rangle |b_{\nu'}\rangle = |f_\nu\rangle |b_{\nu'}\rangle` iff
`\sum_{m=0}^{t-1} f_{2m} = \sum_{m=0}^{t-1} b_{2m}`, and `0` otherwise. -/
theorem minimalDisorderProj_zero_two_mulVec_orbitTensor (t : ℕ) [NeZero t]
    (f b : Fin (2 * t) → Fin 2) (ν ν' : Fin t) :
    minimalDisorderProj t 0 2 *ᵥ vecTensor (orbitBasisState t f ν) (orbitBasisState t b ν') =
      if (∑ m : Fin t, (f ⟨2 * m.1, by omega⟩ : ℕ)) =
          ∑ m : Fin t, (b ⟨2 * m.1, by omega⟩ : ℕ)
      then vecTensor (orbitBasisState t f ν) (orbitBasisState t b ν')
      else 0 := by
  have hne : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  have hexp :
      vecTensor (orbitBasisState t f ν) (orbitBasisState t b ν') =
        ((Real.sqrt (twoSitePeriod t f : ℝ) : ℂ)⁻¹ *
          (Real.sqrt (twoSitePeriod t b : ℝ) : ℂ)⁻¹) •
          ∑ r₁ : Fin (twoSitePeriod t f), ∑ r₂ : Fin (twoSitePeriod t b),
            (Complex.exp (2 * Real.pi * I * (r₁.1 : ℂ) * (ν.1 : ℂ) / (t : ℂ)) *
              Complex.exp (2 * Real.pi * I * (r₂.1 : ℂ) * (ν'.1 : ℂ) / (t : ℂ))) •
              Pi.single (twoShiftState t r₁.1 f, twoShiftState t r₂.1 b) (1 : ℂ) := by
    rw [orbitBasisState_def, orbitBasisState_def]
    dsimp only
    simp_rw [siteShift_two_mul_pow_mulVec_single]
    ext ⟨σ, ρ⟩
    simp only [vecTensor_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [← vecTensor_piSingle_eq, vecTensor_apply]
    ring
  rw [hexp, Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul, minimalDisorderProj_zero_two_mulVec_single_eq_ite,
    evenSiteSum_twoShiftState]
  split_ifs with h
  · rfl
  · simp

/-- Action of `\mathcal{O}_0^{(3)}` on an arbitrary vector `|\psi_{(\nu,\nu')}\rangle` in the
double-momentum sector (Eqs. 1756 and 1761). -/
theorem minimalDisorderProj_zero_two_mulVec_sectorState (t : ℕ) [NeZero t]
    (ν ν' : Fin t) (S T : Finset (Fin (2 * t) → Fin 2))
    (C : (Fin (2 * t) → Fin 2) → (Fin (2 * t) → Fin 2) → ℂ) :
    minimalDisorderProj t 0 2 *ᵥ
        (∑ f ∈ S, ∑ b ∈ T,
          C f b • vecTensor (orbitBasisState t f ν) (orbitBasisState t b ν')) =
      ∑ f ∈ S, ∑ b ∈ T,
        (if (∑ m : Fin t, (f ⟨2 * m.1, by omega⟩ : ℕ)) =
            ∑ m : Fin t, (b ⟨2 * m.1, by omega⟩ : ℕ)
        then C f b • vecTensor (orbitBasisState t f ν) (orbitBasisState t b ν')
        else 0) := by
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.mulVec_smul, minimalDisorderProj_zero_two_mulVec_orbitTensor]
  split_ifs <;> simp

end Papers.arxiv_2402_19096
