module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjun Bao, Qing Xiang, Meng Zhao,
   "Partial Difference Sets with Denniston Parameters in Elementary Abelian $p$-Groups",
   arXiv:2407.15632, https://arxiv.org/abs/2407.15632. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15632.GroupRingPDS
public import PaperLib.Combinatorics.DifferenceSet.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.NumberTheory.MulChar.Basic

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

/-!
# Projective Two-Intersection Sets and Maximal `(n, d)`-Arcs

This module formalizes projective $(n, m, h_1, h_2)$ two-intersection sets, their affine cones
$\Omega = \mathbb{F}_q^* \mathcal{O}$, Lemma 1.1, Lemma 2.2, and maximal $(n, d)$-arcs in
$\mathrm{PG}(2, q)$ from Sections 1 and 2 of Jingjun Bao, Qing Xiang, and Meng Zhao, *Partial
Difference Sets with Denniston Parameters in Elementary Abelian $p$-Groups* (`arXiv:2407.15632`),
stated directly on `Projectivization` and the shared canonical carriers
`Finset.IsPartialDifferenceSet` and `Finset.IsRegularPDS` from
`PaperLib.Combinatorics.DifferenceSet.Defs`, under standard Lean axioms.

## Main declarations

- `IsProjectiveTwoIntersectionSet`, `projectiveCone`, `smul_projectiveCone`,
  `isNegClosed_projectiveCone`, `isProjectiveTwoIntersectionSet_iff_nonprincipal_addChar`,
  `isProjectiveTwoIntersectionSet_iff_isPartialDifferenceSet_cone`,
  `isRegularPDS_cone_of_isProjectiveTwoIntersectionSet`, `not_isProjectiveTwoIntersectionSet_empty`,
  `not_isProjectiveTwoIntersectionSet_univ`: projective $(n, m, h_1, h_2)$ sets, cone
  $\Omega = \mathbb{F}_q^* \mathcal{O}$, Lemma 2.2, Lemma 1.1, and boundary counterexamples for
  $\mathcal{O} = \emptyset$ and $\mathcal{O} = \mathrm{PG}(m-1, q)$.
- `IsArc`, `IsMaximalArc`, `ncard_le_of_isArc`, `ncard_inter_line_eq_zero_or_d_of_isMaximalArc`,
  `isProjectiveTwoIntersectionSet_of_isMaximalArc`, `dvd_card_of_isMaximalArc`,
  `isMaximalArc_univ_fano`: $(n, d)$-arcs in $\mathrm{PG}(2, q)$, size bound
  $n \le 1 + (q+1)(d-1)$, two-intersection property, divisibility $d \mid q$ for $d \le q$, and
  boundary counterexample at $d = q + 1$.

## Source correspondence

- `main.tex` (compiled lines 49–593):
  - Section 1, lines 100–109 (Lemma 1.1): `IsProjectiveTwoIntersectionSet`, `projectiveCone`,
    `smul_projectiveCone`, `isProjectiveTwoIntersectionSet_iff_isPartialDifferenceSet_cone`,
    `isRegularPDS_cone_of_isProjectiveTwoIntersectionSet`,
    `not_isProjectiveTwoIntersectionSet_empty`, `not_isProjectiveTwoIntersectionSet_univ`.
  - Section 1, lines 111–116: `IsArc`, `IsMaximalArc`, `ncard_le_of_isArc`,
    `ncard_inter_line_eq_zero_or_d_of_isMaximalArc`,
    `isProjectiveTwoIntersectionSet_of_isMaximalArc`, `dvd_card_of_isMaximalArc`,
    `isMaximalArc_univ_fano`.
  - Section 2, lines 163–175 (Lemma 2.2):
    `isProjectiveTwoIntersectionSet_iff_nonprincipal_addChar`.
-/

public section

namespace Papers.arxiv_2407_15632

open scoped LinearAlgebra.Projectivization

/-! ### 1. Projective `(n, m, h₁, h₂)` Sets, Cone `Ω`, Lemma 2.2, and Lemma 1.1 -/

section ProjectiveTwoIntersection

/-- A *projective `(n, m, h₁, h₂)` set* in `PG(m - 1, K) = ℙ K V` (where `dim_K V = m`) is a
nonempty proper subset `O` of `n` projective points such that every hyperplane `H ≤ V`
(`dim_K H = m - 1`) meets `O` in either `h₁` or `h₂` points. -/
def IsProjectiveTwoIntersectionSet (K V : Type*) [Field K]
    [AddCommGroup V] [Module K V] (n m h₁ h₂ : ℕ) (O : Set (ℙ K V)) : Prop :=
  Module.finrank K V = m ∧ O.Nonempty ∧ O ≠ Set.univ ∧ O.ncard = n ∧
    ∀ H : Submodule K V, Module.finrank K H = m - 1 →
      (O ∩ {p : ℙ K V | p.submodule ≤ H}).ncard = h₁ ∨
        (O ∩ {p : ℙ K V | p.submodule ≤ H}).ncard = h₂

/-- Definitional unfolding of `IsProjectiveTwoIntersectionSet`. -/
theorem isProjectiveTwoIntersectionSet_def (K V : Type*) [Field K]
    [AddCommGroup V] [Module K V] (n m h₁ h₂ : ℕ) (O : Set (ℙ K V)) :
    IsProjectiveTwoIntersectionSet K V n m h₁ h₂ O =
      (Module.finrank K V = m ∧ O.Nonempty ∧ O ≠ Set.univ ∧ O.ncard = n ∧
        ∀ H : Submodule K V, Module.finrank K H = m - 1 →
          (O ∩ {p : ℙ K V | p.submodule ≤ H}).ncard = h₁ ∨
            (O ∩ {p : ℙ K V | p.submodule ≤ H}).ncard = h₂) := by rfl

/-- Characterization of `IsProjectiveTwoIntersectionSet`. -/
@[simp, grind =]
theorem isProjectiveTwoIntersectionSet_iff {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {n m h₁ h₂ : ℕ} {O : Set (ℙ K V)} :
    IsProjectiveTwoIntersectionSet K V n m h₁ h₂ O ↔
      Module.finrank K V = m ∧ O.Nonempty ∧ O ≠ Set.univ ∧ O.ncard = n ∧
        ∀ H : Submodule K V, Module.finrank K H = m - 1 →
          (O ∩ {p : ℙ K V | p.submodule ≤ H}).ncard = h₁ ∨
            (O ∩ {p : ℙ K V | p.submodule ≤ H}).ncard = h₂ := by exact Iff.rfl

/-- The affine cone `Ω = {v ∈ V \ {0} | ⟨v⟩ ∈ O}` of nonzero vectors corresponding to a
projective point set `O ⊆ ℙ K V`. -/
noncomputable def projectiveCone (K V : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] (O : Set (ℙ K V)) : Finset V := by
  let _ : Finite V := Module.finite_of_finite K
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidablePred (fun v : V ↦ ∃ hv : v ≠ 0, Projectivization.mk K v hv ∈ O) :=
    Classical.decPred _
  exact ({v : V | ∃ hv : v ≠ 0, Projectivization.mk K v hv ∈ O} : Set V).toFinset

/-- Membership characterization of `projectiveCone`. -/
@[simp, grind =]
theorem mem_projectiveCone_iff {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] {O : Set (ℙ K V)} {v : V} :
    v ∈ projectiveCone K V O ↔ ∃ hv : v ≠ 0, Projectivization.mk K v hv ∈ O := by
  simp [projectiveCone]

theorem zero_notMem_projectiveCone {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] (O : Set (ℙ K V)) :
    (0 : V) ∉ projectiveCone K V O := by simp

theorem smul_mem_projectiveCone_iff {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] (O : Set (ℙ K V)) (c : Kˣ) (v : V) :
    c • v ∈ projectiveCone K V O ↔ v ∈ projectiveCone K V O := by
  simp only [mem_projectiveCone_iff]
  refine ⟨fun ⟨hcv, hmem⟩ ↦ ?_, fun ⟨hv, hmem⟩ ↦ ?_⟩
  · have hv : v ≠ 0 := fun h ↦ hcv (by simp [h])
    exact ⟨hv, ((Projectivization.mk_eq_mk_iff K (c • v) v hcv hv).mpr ⟨c, rfl⟩) ▸ hmem⟩
  · have hcv : c • v ≠ 0 := smul_ne_zero c.ne_zero hv
    exact ⟨hcv, ((Projectivization.mk_eq_mk_iff K (c • v) v hcv hv).mpr ⟨c, rfl⟩).symm ▸ hmem⟩

/-- `Kˣ`-invariance of the affine cone `Ω = projectiveCone K V O`. -/
theorem smul_projectiveCone {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [DecidableEq V]
    (O : Set (ℙ K V)) (c : Kˣ) :
    (projectiveCone K V O).image (c • ·) = projectiveCone K V O := by
  ext v; simp only [Finset.mem_image]
  exact ⟨fun ⟨w, hw, hcw⟩ ↦ hcw ▸ (smul_mem_projectiveCone_iff O c w).mpr hw,
    fun hv ↦ ⟨c⁻¹ • v, (smul_mem_projectiveCone_iff O c⁻¹ v).mpr hv, by simp⟩⟩

theorem isNegClosed_projectiveCone {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] (O : Set (ℙ K V)) :
    (projectiveCone K V O).IsNegClosed := by
  intro v hv
  have h1 : (-1 : Kˣ) • v = -v := by simp [Units.smul_def]
  rw [← h1]; exact (smul_mem_projectiveCone_iff O (-1 : Kˣ) v).mpr hv

private theorem exists_unit_smul_rep_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v : V} (hv : v ≠ 0) : ∃ c : Kˣ, c • (Projectivization.mk K v hv).rep = v :=
  (Projectivization.mk_eq_mk_iff K v (Projectivization.mk K v hv).rep hv
    (Projectivization.mk K v hv).rep_ne_zero).mp (Projectivization.mk K v hv).mk_rep.symm

private theorem mk_unit_smul_rep {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (q : ℙ K V) (c : Kˣ) :
    Projectivization.mk K (c • q.rep) (smul_ne_zero c.ne_zero q.rep_ne_zero) = q :=
  ((Projectivization.mk_eq_mk_iff K (c • q.rep) q.rep
    (smul_ne_zero c.ne_zero q.rep_ne_zero) q.rep_ne_zero).mpr ⟨c, rfl⟩).trans q.mk_rep

private theorem choose_unit_smul_rep {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (q : ℙ K V) (c : Kˣ) :
    Classical.choose
      (exists_unit_smul_rep_eq (K := K) (V := V) (smul_ne_zero c.ne_zero q.rep_ne_zero)) = c := by
  have hcv := smul_ne_zero c.ne_zero q.rep_ne_zero
  have hc_spec := Classical.choose_spec (exists_unit_smul_rep_eq (K := K) (V := V) hcv)
  have hrep : (Projectivization.mk K (c • q.rep) hcv).rep = q.rep :=
    congrArg Projectivization.rep (mk_unit_smul_rep q c)
  have hc_spec' :=
    (congrArg (Classical.choose
      (exists_unit_smul_rep_eq (K := K) (V := V) hcv) • ·) hrep).symm.trans hc_spec
  rw [Units.smul_def] at hc_spec'
  exact Units.ext (smul_left_injective (M := V) K q.rep_ne_zero hc_spec')

private theorem finite_projectivization {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] (hK : Finite K) : Finite (ℙ K V) := by
  let _ : Finite V := Module.finite_of_finite K
  exact Finite.of_surjective (fun v : {v : V // v ≠ 0} ↦ Projectivization.mk K v.1 v.2)
    (fun p ↦ ⟨⟨p.rep, p.rep_ne_zero⟩, p.mk_rep⟩)

private theorem sum_projectiveCone {K V α : Type*} [Field K] [Fintype K] [Fintype Kˣ]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommMonoid α] (O : Set (ℙ K V)) (OFin : Finset (ℙ K V))
    (hOFin : (OFin : Set (ℙ K V)) = O) (f : V → α) :
    ∑ v ∈ projectiveCone K V O, f v =
      ∑ q ∈ OFin, ∑ c : Kˣ, f ((c : K) • q.rep) := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun v hv ↦ (Projectivization.mk K v (mem_projectiveCone_iff.mp hv).1,
      Classical.choose
        (exists_unit_smul_rep_eq (K := K) (V := V) (mem_projectiveCone_iff.mp hv).1)))
    (fun v hv ↦ by
      simp only [Finset.mem_product, Finset.mem_univ, and_true]
      rw [← Finset.mem_coe, hOFin]
      exact (mem_projectiveCone_iff.mp hv).2)
    (fun v₁ hv₁ v₂ hv₂ heq ↦ by
      have hc₁ := Classical.choose_spec
        (exists_unit_smul_rep_eq (K := K) (V := V) (mem_projectiveCone_iff.mp hv₁).1)
      have hc₂ := Classical.choose_spec
        (exists_unit_smul_rep_eq (K := K) (V := V) (mem_projectiveCone_iff.mp hv₂).1)
      exact hc₁.symm.trans ((congrArg₂ (fun (c : Kˣ) (p : ℙ K V) ↦ (c : K) • p.rep)
        (Prod.mk.inj heq).2 (Prod.mk.inj heq).1).trans hc₂))
    (fun ⟨q, c⟩ hqc ↦ by
      simp only [Finset.mem_product, Finset.mem_univ, and_true] at hqc
      rw [← Finset.mem_coe, hOFin] at hqc
      exact ⟨c • q.rep, mem_projectiveCone_iff.mpr
        ⟨smul_ne_zero c.ne_zero q.rep_ne_zero, by rwa [mk_unit_smul_rep]⟩,
        Prod.ext (mk_unit_smul_rep q c) (choose_unit_smul_rep q c)⟩)
    (fun v hv ↦ congrArg f (Classical.choose_spec
      (exists_unit_smul_rep_eq (K := K) (V := V) (mem_projectiveCone_iff.mp hv).1)).symm)

private theorem card_projectiveCone_eq {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] (O : Set (ℙ K V)) :
    (projectiveCone K V O).card = (Fintype.card K - 1) * O.ncard := by
  classical
  let _ := Classical.decEq K
  let _ : Finite (ℙ K V) := finite_projectivization inferInstance
  let _ : Fintype (ℙ K V) := Fintype.ofFinite (ℙ K V)
  let OFin : Finset (ℙ K V) := O.toFinset
  rw [Finset.card_eq_sum_ones, sum_projectiveCone O OFin (Set.coe_toFinset O),
    Set.ncard_eq_toFinset_card']
  simp [OFin, Fintype.card_units, mul_comm]

private theorem evalAddFinset_mulShift_cone_eq {K E : Type*} [Field K] [Fintype K]
    [Field E] [Finite E] [Algebra K E] (O : Set (ℙ K E)) (a : E) :
    evalAddFinset ((AddChar.FiniteField.stdAddChar E).mulShift a) (projectiveCone K E O) =
      ((Fintype.card K : ℤ) *
        ((O ∩ {p : ℙ K E | p.submodule ≤ LinearMap.ker
          (Algebra.trace K E ∘ₗ LinearMap.mulLeft K a)}).ncard : ℤ) -
        (O.ncard : ℤ) : ℤ) := by
  classical
  let _ := Classical.decEq K
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Finite (ℙ K E) := finite_projectivization inferInstance
  let _ : Fintype (ℙ K E) := Fintype.ofFinite (ℙ K E)
  let p := ringChar K
  have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have hcharE : CharP E p := ⟨fun x ↦ by
    rw [← map_natCast (algebraMap K E) x, map_eq_zero_iff _ (algebraMap K E).injective,
      CharP.cast_eq_zero_iff K p]⟩
  have hpE : ringChar E = p := ringChar.eq_iff.mpr hcharE
  have hpE_prime : Fact (ringChar E).Prime := ⟨hpE ▸ hp_prime.1⟩
  have hneK : NeZero (ringChar K) := ⟨hp_prime.1.ne_zero⟩
  have hneE : NeZero (ringChar E) := ⟨hpE_prime.1.ne_zero⟩
  let _ : CharP E (ringChar E) := ringChar.charP E
  let _ : Algebra (ZMod (ringChar E)) E := ZMod.algebra E (ringChar E)
  let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  have htrace_char (x : E) :
      AddChar.FiniteField.stdAddChar E (a * x) =
        AddChar.FiniteField.stdAddChar K (Algebra.trace K E (a * x)) := by
    rw [AddChar.FiniteField.stdAddChar_apply, AddChar.FiniteField.stdAddChar_apply]
    have hcast : ∀ (n : ℕ) [NeZero n] [CharP E n] (instA : Algebra (ZMod n) E), n = ringChar K →
        ZMod.stdAddChar (@Algebra.trace (ZMod n) E _ _ instA (a * x)) =
          ZMod.stdAddChar (Algebra.trace (ZMod (ringChar K)) K (Algebra.trace K E (a * x))) := by
      intro n _ _ instA hn; subst hn
      let _ : Algebra (ZMod (ringChar K)) E := instA
      rw [Algebra.trace_trace]
    exact hcast (ringChar E) _ hpE
  let OFin : Finset (ℙ K E) := O.toFinset
  let H : Submodule K E := LinearMap.ker (Algebra.trace K E ∘ₗ LinearMap.mulLeft K a)
  let OHFin : Finset (ℙ K E) := OFin.filter fun q : ℙ K E ↦ q.submodule ≤ H
  have hOH_card : OHFin.card = (O ∩ {q : ℙ K E | q.submodule ≤ H}).ncard := by
    have hset : (OHFin : Set (ℙ K E)) = O ∩ {q : ℙ K E | q.submodule ≤ H} := by
      ext q; simp [OHFin, OFin]
    rw [← hset, Set.ncard_coe_finset]
  have hO_card : OFin.card = O.ncard := (Set.ncard_eq_toFinset_card' O).symm
  have horbit (q : ℙ K E) :
      (∑ c : Kˣ, AddChar.FiniteField.stdAddChar E (a * ((c : K) • q.rep))) =
        if q.submodule ≤ H then (Fintype.card K : ℂ) - 1 else -1 := by
    have hrew (c : Kˣ) :
        AddChar.FiniteField.stdAddChar E (a * ((c : K) • q.rep)) =
          AddChar.FiniteField.stdAddChar K ((Algebra.trace K E (a * q.rep)) * (c : K)) := by
      rw [htrace_char]; congr 1
      rw [Algebra.mul_smul_comm (c : K) a q.rep, LinearMap.map_smul, smul_eq_mul, mul_comm]
    simp_rw [hrew]
    have hsub_iff : q.submodule ≤ H ↔ Algebra.trace K E (a * q.rep) = 0 := by
      rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]; simp [H]
    rw [hsub_iff]
    split_ifs with ht0
    · simp [ht0, Fintype.card_units, Nat.cast_sub (Fintype.one_lt_card.le)]
    · have hbij :
          (∑ c : Kˣ, AddChar.FiniteField.stdAddChar K ((Algebra.trace K E (a * q.rep)) * (c : K))) =
            ∑ x ∈ Finset.univ.erase (0 : K),
              AddChar.FiniteField.stdAddChar K ((Algebra.trace K E (a * q.rep)) * x) :=
        Finset.sum_bij (fun c _ ↦ (c : K))
          (fun c _ ↦ Finset.mem_erase.mpr ⟨c.ne_zero, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Units.ext h)
          (fun x hx ↦ ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij]
      simpa only [AddChar.mulShift_apply, mul_comm] using
        AddChar.sum_mulShift_erase_zero_of_ne_zero
          (AddChar.FiniteField.isPrimitive_stdAddChar K) ht0
  rw [evalAddFinset_def, sum_projectiveCone O OFin (Set.coe_toFinset O)]
  simp_rw [AddChar.mulShift_apply, horbit, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  have hcard_not : (OFin.filter (fun q : ℙ K E ↦ ¬ q.submodule ≤ H)).card =
      OFin.card - OHFin.card := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := OFin) (p := fun q : ℙ K E ↦ q.submodule ≤ H)
    change OHFin.card + (OFin.filter (fun q : ℙ K E ↦ ¬ q.submodule ≤ H)).card = OFin.card at htot
    omega
  change (OHFin.card : ℂ) * ((Fintype.card K : ℂ) - 1) +
      ((OFin.filter (fun q : ℙ K E ↦ ¬ q.submodule ≤ H)).card : ℂ) * (-1 : ℂ) = _
  rw [hcard_not, Nat.cast_sub (Finset.card_filter_le _ _), hOH_card, hO_card]
  push_cast; ring

private theorem hyperplane_iff_ker_trace_mulLeft {K E : Type*} [Field K] [Finite K]
    [Field E] [Finite E] [Algebra K E] {m : ℕ} (hm : Module.finrank K E = m) (hm2 : 2 ≤ m)
    (H : Submodule K E) :
    Module.finrank K H = m - 1 ↔
      ∃ a : E, a ≠ 0 ∧ H = LinearMap.ker (Algebra.trace K E ∘ₗ LinearMap.mulLeft K a) := by
  let traceMap : E →ₗ[K] (E →ₗ[K] K) :=
    { toFun := fun a ↦ Algebra.trace K E ∘ₗ LinearMap.mulLeft K a
      map_add' := fun a b ↦ by ext x; simp [add_mul, map_add]
      map_smul' := fun c a ↦ by
        ext x; have hsmul : (c • a) * x = c • (a * x) := smul_mul_assoc c a x; simp [hsmul] }
  have htrace_inj : Function.Injective traceMap := by
    rw [injective_iff_map_eq_zero]; intro a ha; by_contra ha0
    have hpE_prime : Fact (ringChar E).Prime := ⟨CharP.char_is_prime E _⟩
    have hneE : NeZero (ringChar E) := ⟨hpE_prime.1.ne_zero⟩
    let _ : CharP E (ringChar E) := ringChar.charP E
    let _ : CharP K (ringChar E) := ⟨fun x ↦ by
      rw [← map_eq_zero_iff (algebraMap K E) (algebraMap K E).injective, map_natCast]
      exact CharP.cast_eq_zero_iff E (ringChar E) x⟩
    let _ : Algebra (ZMod (ringChar E)) E := ZMod.algebra E (ringChar E)
    let _ : Algebra (ZMod (ringChar E)) K := ZMod.algebra K (ringChar E)
    obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate E ha0
    have h0 : Algebra.trace K E (a * b) = 0 := DFunLike.congr_fun ha b
    have htr : Algebra.trace (ZMod (ringChar E)) E (a * b) =
        Algebra.trace (ZMod (ringChar E)) K (Algebra.trace K E (a * b)) :=
      (Algebra.trace_trace (R := ZMod (ringChar E)) (S := K) (T := E) (a * b)).symm
    rw [h0, map_zero] at htr; exact hb htr
  have htrace_surj : Function.Surjective traceMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp htrace_inj
  constructor
  · intro hH
    have hquot : Module.finrank K (E ⧸ H) = 1 := by
      have hadd := Submodule.finrank_quotient_add_finrank H; omega
    let e : (E ⧸ H) ≃ₗ[K] K := LinearEquiv.ofFinrankEq (E ⧸ H) K
      (hquot.trans (Module.finrank_self K).symm)
    obtain ⟨a, ha_eq⟩ := htrace_surj (e.toLinearMap.comp H.mkQ)
    have ha0 : a ≠ 0 := by
      rintro rfl
      obtain ⟨x, hx⟩ := (e.surjective.comp (Submodule.mkQ_surjective H)) 1
      change (e.toLinearMap.comp H.mkQ) x = 1 at hx
      rw [← ha_eq] at hx; simp [traceMap] at hx
    refine ⟨a, ha0, ?_⟩
    change H = LinearMap.ker (traceMap a); rw [ha_eq]; ext x; simp
  · rintro ⟨a, ha0, rfl⟩
    let φ : E →ₗ[K] K := traceMap a
    have hφ_ne : φ ≠ 0 := fun h0 ↦ ha0 (htrace_inj (h0.trans (map_zero traceMap).symm))
    have hrange : LinearMap.range φ = ⊤ := by
      rw [Submodule.eq_top_iff']; intro c
      have hex : ∃ x : E, φ x ≠ 0 := by
        by_contra hall; push Not at hall; exact hφ_ne (LinearMap.ext hall)
      obtain ⟨x, hx⟩ := hex
      exact ⟨(c * (φ x)⁻¹) • x, by simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx]⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hφ_ker : LinearMap.ker φ = LinearMap.ker (Algebra.trace K E ∘ₗ LinearMap.mulLeft K a) :=
      rfl
    rw [hrange, finrank_top, Module.finrank_self, hm, hφ_ker] at hrk
    omega

/-- **Lemma 2.2 (Wan 1997)**: Over an `m`-dimensional finite field extension `E / K`
(`m ≥ 2`, `|K| = q`), a nonempty proper `n`-subset `O ⊆ PG(m - 1, q)` is a projective
`(n, m, h₁, h₂)` set iff every nonprincipal additive character `ψ_a` (`a ≠ 0`) of `E` evaluates
on the cone `Ω = projectiveCone K E O` to `q * h₁ - n` or `q * h₂ - n`. -/
theorem isProjectiveTwoIntersectionSet_iff_nonprincipal_addChar
    {K E : Type*} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
    {n m h₁ h₂ q : ℕ} (hq : Fintype.card K = q) (hm : Module.finrank K E = m) (hm2 : 2 ≤ m)
    {O : Set (ℙ K E)} (hne : O.Nonempty) (hproper : O ≠ Set.univ) (hncard : O.ncard = n) :
    IsProjectiveTwoIntersectionSet K E n m h₁ h₂ O ↔
      ∀ a : E, a ≠ 0 →
        evalAddFinset ((AddChar.FiniteField.stdAddChar E).mulShift a) (projectiveCone K E O) =
            (((q : ℤ) * h₁ - n : ℤ) : ℂ) ∨
          evalAddFinset ((AddChar.FiniteField.stdAddChar E).mulShift a) (projectiveCone K E O) =
            (((q : ℤ) * h₂ - n : ℤ) : ℂ) := by
  rw [isProjectiveTwoIntersectionSet_iff]
  simp only [hm, hne, hproper, hncard, true_and, ne_eq, not_false_eq_true]
  have hcast_iff (k h : ℕ) :
      (((q : ℤ) * k - n : ℤ) : ℂ) = (((q : ℤ) * h - n : ℤ) : ℂ) ↔ k = h := by
    rw [Int.cast_inj]
    have hq_pos : (0 : ℤ) < q := by have : 0 < Fintype.card K := Fintype.card_pos; omega
    exact ⟨fun heq ↦ Nat.cast_injective
      (mul_left_cancel₀ (ne_of_gt hq_pos) (by omega : (q : ℤ) * k = (q : ℤ) * h)),
      fun h ↦ h ▸ rfl⟩
  constructor
  · intro hH a ha0
    have hdim := (hyperplane_iff_ker_trace_mulLeft hm hm2 _).mpr ⟨a, ha0, rfl⟩
    rw [evalAddFinset_mulShift_cone_eq, hq, hncard]
    rcases hH _ hdim with hh1 | hh2
    · exact Or.inl (by rw [hh1])
    · exact Or.inr (by rw [hh2])
  · intro hchar H hH
    obtain ⟨a, ha0, rfl⟩ := (hyperplane_iff_ker_trace_mulLeft hm hm2 H).mp hH
    have hc := hchar a ha0
    rw [evalAddFinset_mulShift_cone_eq, hq, hncard] at hc
    rcases hc with hc1 | hc2
    · exact Or.inl ((hcast_iff _ h₁).mp hc1)
    · exact Or.inr ((hcast_iff _ h₂).mp hc2)

private def projectivizationEquiv {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) : ℙ K V ≃ ℙ K W where
  toFun := Projectivization.map e.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
  left_inv x := by
    induction x using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]
  right_inv y := by
    induction y using Projectivization.ind with | h w hw => simp [Projectivization.map_mk]

private theorem projectivizationEquiv_image_eq_univ_iff {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (O : Set (ℙ K V)) :
    projectivizationEquiv e '' O = Set.univ ↔ O = Set.univ := by
  have huniv : projectivizationEquiv e '' Set.univ = Set.univ :=
    Set.image_univ_of_surjective (projectivizationEquiv e).surjective
  exact ⟨fun h ↦ Set.image_injective.mpr (projectivizationEquiv e).injective (h.trans huniv.symm),
    fun h ↦ h ▸ huniv⟩

private theorem isProjectiveTwoIntersectionSet_map_iff {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) {n m h₁ h₂ : ℕ} {O : Set (ℙ K V)} :
    IsProjectiveTwoIntersectionSet K W n m h₁ h₂ (projectivizationEquiv e '' O) ↔
      IsProjectiveTwoIntersectionSet K V n m h₁ h₂ O := by
  let fP := projectivizationEquiv e
  have hsub_iff (H : Submodule K V) (p : ℙ K V) :
      (fP p).submodule ≤ H.map e.toLinearMap ↔ p.submodule ≤ H := by
    induction p using Projectivization.ind with
    | h v hv =>
      simp only [fP, projectivizationEquiv, Equiv.coe_fn_mk, Projectivization.map_mk,
        Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem, Submodule.mem_map,
        LinearEquiv.coe_coe]
      exact ⟨fun ⟨u, hu, heu⟩ ↦ e.injective heu ▸ hu, fun hvH ↦ ⟨v, hvH, rfl⟩⟩
  simp only [isProjectiveTwoIntersectionSet_iff, e.finrank_eq.symm, Set.image_nonempty,
    ne_eq, projectivizationEquiv_image_eq_univ_iff]
  rw [Set.ncard_image_of_injective O fP.injective]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · intro hW H hH
    have hinter : (fP '' O) ∩ {q : ℙ K W | q.submodule ≤ H.map e.toLinearMap} =
        fP '' (O ∩ {p : ℙ K V | p.submodule ≤ H}) := by
      ext q; rcases fP.surjective q with ⟨p, rfl⟩
      simp only [Set.mem_inter_iff, Set.mem_image, fP.injective.eq_iff, exists_eq_right,
        Set.mem_ofPred_eq, hsub_iff]
    have hres := hW (H.map e.toLinearMap) (by rw [LinearEquiv.finrank_map_eq, hH])
    dsimp only [fP] at hinter
    rwa [hinter, Set.ncard_image_of_injective _ fP.injective] at hres
  · intro hV H' hH'
    let H : Submodule K V := H'.map e.symm.toLinearMap
    have hmapH : H.map e.toLinearMap = H' := by ext w; simp [H]
    have hinter : (fP '' O) ∩ {q : ℙ K W | q.submodule ≤ H'} =
        fP '' (O ∩ {p : ℙ K V | p.submodule ≤ H}) := by
      rw [← hmapH]; ext q; rcases fP.surjective q with ⟨p, rfl⟩
      simp only [Set.mem_inter_iff, Set.mem_image, fP.injective.eq_iff, exists_eq_right,
        Set.mem_ofPred_eq, hsub_iff]
    have hres := hV H (by rw [LinearEquiv.finrank_map_eq, hH'])
    dsimp only [fP] at hinter
    rw [hinter, Set.ncard_image_of_injective _ fP.injective]
    exact hres

private theorem projectiveCone_map {K V W : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (e : V ≃ₗ[K] W) (O : Set (ℙ K V)) :
    projectiveCone K W (projectivizationEquiv e '' O) =
      (projectiveCone K V O).map e.toEmbedding := by
  ext w
  simp only [mem_projectiveCone_iff, Finset.mem_map, Function.Embedding.coeFn_mk, Set.mem_image]
  constructor
  · rintro ⟨hw, p, hp, hmk⟩
    have hsymw : e.symm w ≠ 0 := fun h0 ↦ hw (by simpa using congrArg e h0)
    refine ⟨e.symm w, ⟨hsymw, ?_⟩, e.apply_symm_apply w⟩
    have hmk' : Projectivization.mk K w hw =
        projectivizationEquiv e (Projectivization.mk K (e.symm w) hsymw) := by
      simp [projectivizationEquiv, Projectivization.map_mk]
    exact ((projectivizationEquiv e).injective (hmk.trans hmk')) ▸ hp
  · rintro ⟨v, ⟨hv, hp⟩, rfl⟩
    exact ⟨by simp [hv], ⟨Projectivization.mk K v hv, hp,
      by simp [projectivizationEquiv, Projectivization.map_mk]⟩⟩

private theorem two_le_finrank_of_nonempty_ne_univ {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {O : Set (ℙ K V)} (hne : O.Nonempty) (hproper : O ≠ Set.univ) : 2 ≤ Module.finrank K V := by
  by_contra hlt
  rcases (show Module.finrank K V = 0 ∨ Module.finrank K V = 1 by omega) with h0 | h1
  · have hbot : (⊤ : Submodule K V) = ⊥ := Submodule.finrank_eq_zero.mp (by simpa using h0)
    rcases hne with ⟨p, _⟩
    exact p.rep_ne_zero ((Submodule.mem_bot K).mp (hbot ▸ Submodule.mem_top))
  · obtain ⟨p₀, hp₀⟩ := hne
    apply hproper; ext p; simp only [Set.mem_univ, iff_true]
    have hsub_eq : p.submodule = p₀.submodule := Submodule.eq_of_le_of_finrank_eq
      (Submodule.eq_top_of_finrank_eq (p₀.finrank_submodule.trans h1.symm) ▸ le_top)
      (p.finrank_submodule.trans p₀.finrank_submodule.symm)
    rwa [Projectivization.submodule_injective hsub_eq]

/-- **Lemma 1.1**: Let `O` be a nonempty proper `n`-subset of `PG(m - 1, q) = ℙ K V` (`|K| = q`,
`dim_K V = m`) and `Ω = projectiveCone K V O` be its cone of nonzero vectors. Then `O` is a
projective `(n, m, h₁, h₂)` set iff `Ω` is a `(q^m, (q - 1) * n, l, μ)`-PDS in `(V, +)`, where
`μ = (q - 1) * n + (q * h₁ - n) * (q * h₂ - n)` and `l = μ + q * (h₁ + h₂) - 2 * n`. -/
theorem isProjectiveTwoIntersectionSet_iff_isPartialDifferenceSet_cone
    {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [Fintype V] [DecidableEq V]
    {n m h₁ h₂ q l μ : ℕ} (hq : Fintype.card K = q) (hm : Module.finrank K V = m)
    {O : Set (ℙ K V)} (hne : O.Nonempty) (hproper : O ≠ Set.univ) (hncard : O.ncard = n)
    (hμ : (μ : ℤ) = ((q : ℤ) - 1) * n + ((q : ℤ) * h₁ - n) * ((q : ℤ) * h₂ - n))
    (hl : (l : ℤ) = (μ : ℤ) + (q : ℤ) * (h₁ + h₂) - 2 * n) :
    IsProjectiveTwoIntersectionSet K V n m h₁ h₂ O ↔
      (projectiveCone K V O).IsPartialDifferenceSet (q ^ m) ((q - 1) * n) l μ := by
  classical
  have hm2 : 2 ≤ m := hm ▸ two_le_finrank_of_nonempty_ne_univ hne hproper
  let p := ringChar K
  have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  obtain ⟨f, hf_pos, hq_pow⟩ := FiniteField.card K p
  have hq_eq_pf : q = p ^ (f : ℕ) := hq.symm.trans hq_pow
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  let L := GaloisField p ((f : ℕ) * m)
  let _ : Fintype L := Fintype.ofFinite L
  have hfm_ne : (f : ℕ) * m ≠ 0 := Nat.mul_ne_zero f.pos.ne' (by omega)
  have hL_card : Nat.card L = p ^ ((f : ℕ) * m) := GaloisField.card p ((f : ℕ) * m) hfm_ne
  have hL_finrank : Module.finrank (ZMod p) L = (f : ℕ) * m := by
    have ht := Module.natCard_eq_pow_finrank (K := ZMod p) (V := L)
    rw [hL_card, Nat.card_eq_fintype_card, ZMod.card] at ht
    exact (Nat.pow_right_injective hp_prime.1.two_le ht).symm
  let Ksub : IntermediateField (ZMod p) L := IntermediateField.frobeniusPow (ZMod p) L (f : ℕ)
  have hKsub_card : Nat.card Ksub = p ^ (f : ℕ) := by
    rw [IntermediateField.natCard_frobeniusPow, Nat.card_eq_fintype_card, ZMod.card, hL_finrank,
      Nat.gcd_eq_left (dvd_mul_right (f : ℕ) m)]
  let eK : K ≃ₐ[ZMod p] Ksub :=
    (GaloisField.algEquivGaloisField (h := by rw [Nat.card_eq_fintype_card, hq_pow])).trans
      (GaloisField.algEquivGaloisField (h := hKsub_card)).symm
  let _ : Algebra K L := RingHom.toAlgebra ((algebraMap Ksub L).comp eK.toRingHom)
  have hfin_KL : Module.finrank K L = m := by
    have hcard_tower := Module.natCard_eq_pow_finrank (K := K) (V := L)
    rw [hL_card, Nat.card_eq_fintype_card, hq_pow, ← pow_mul] at hcard_tower
    exact (Nat.mul_left_cancel f.pos (Nat.pow_right_injective hp_prime.1.two_le hcard_tower)).symm
  let e : V ≃ₗ[K] L := LinearEquiv.ofFinrankEq V L (hm.trans hfin_KL.symm)
  let fP := projectivizationEquiv e
  let O' : Set (ℙ K L) := fP '' O
  rw [← isProjectiveTwoIntersectionSet_map_iff e,
    isProjectiveTwoIntersectionSet_iff_nonprincipal_addChar hq hfin_KL hm2 (hne.image _)
      (fun heq ↦ hproper ((projectivizationEquiv_image_eq_univ_iff e O).mp heq))
      ((Set.ncard_image_of_injective O fP.injective).trans hncard),
    ← e.toAddEquiv.isPartialDifferenceSet_map_iff, ← projectiveCone_map e O]
  let Ω := projectiveCone K L O'
  have hv_eq : Fintype.card L = q ^ m := by
    rw [← Nat.card_eq_fintype_card, hL_card, hq_eq_pf, pow_mul]
  have hk_eq : Ω.card = (q - 1) * n := by
    rw [card_projectiveCone_eq, hq, Set.ncard_image_of_injective O fP.injective, hncard]
  have hroot_poly (z : ℂ) :
      (z = (((q : ℤ) * h₁ - n : ℤ) : ℂ) ∨ z = (((q : ℤ) * h₂ - n : ℤ) : ℂ)) ↔
        z ^ 2 = (((l : ℤ) - μ : ℤ) : ℂ) * z + (((((q - 1) * n : ℕ) : ℤ) - μ : ℤ) : ℂ) := by
    have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (hq ▸ Fintype.card_ne_zero)
    have hlμ_eq : ((l : ℤ) - μ : ℤ) = ((q : ℤ) * h₁ - n) + ((q : ℤ) * h₂ - n) := by linarith
    have hkμ_eq : ((((q - 1) * n : ℕ) : ℤ) - μ : ℤ) =
        -(((q : ℤ) * h₁ - n) * ((q : ℤ) * h₂ - n)) := by zify [hq1] at hμ ⊢; linear_combination -hμ
    rw [hlμ_eq, hkμ_eq]; push_cast
    refine ⟨fun h ↦ by rcases h with rfl | rfl <;> ring, fun hquad ↦ ?_⟩
    have hfac : (z - ((q : ℂ) * h₁ - n)) * (z - ((q : ℂ) * h₂ - n)) = 0 := by
      linear_combination hquad
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2)
  have hall_nonprinc :
      (∀ ψ : AddChar L ℂ, ψ ≠ 1 → evalAddFinset ψ Ω = (((q : ℤ) * h₁ - n : ℤ) : ℂ) ∨
        evalAddFinset ψ Ω = (((q : ℤ) * h₂ - n : ℤ) : ℂ)) ↔
      (∀ a : L, a ≠ 0 →
        evalAddFinset ((AddChar.FiniteField.stdAddChar L).mulShift a) Ω =
            (((q : ℤ) * h₁ - n : ℤ) : ℂ) ∨
          evalAddFinset ((AddChar.FiniteField.stdAddChar L).mulShift a) Ω =
            (((q : ℤ) * h₂ - n : ℤ) : ℂ)) := by
    refine ⟨fun h a ha0 ↦ h _ ((AddChar.FiniteField.isPrimitive_stdAddChar L) ha0), fun h ψ hψ ↦ ?_⟩
    let eqv : AddChar L ℂ ≃ (Multiplicative L →* ℂˣ) :=
      { toFun := fun ψ ↦
          { toFun := fun x ↦ Units.mk0 (ψ (Multiplicative.toAdd x)) (fun h0 ↦ by
              have h1 := congrArg (· * ψ (-Multiplicative.toAdd x)) h0
              rw [zero_mul, ← ψ.map_add_eq_mul, add_neg_cancel, ψ.map_zero_eq_one] at h1
              exact one_ne_zero h1)
            map_one' := Units.ext (by simp)
            map_mul' := fun x y ↦ Units.ext (by simp [ψ.map_add_eq_mul]) }
        invFun := fun φ ↦
          { toFun := fun x ↦ (φ (Multiplicative.ofAdd x) : ℂ)
            map_zero_eq_one' := by simp
            map_add_eq_mul' := fun x y ↦ by simp [ofAdd_add] }
        left_inv := fun ψ ↦ by ext x; simp
        right_inv := fun φ ↦ by ext x; simp }
    let _ : Finite (AddChar L ℂ) := Finite.of_equiv _ eqv.symm
    let _ : Fintype (AddChar L ℂ) := Fintype.ofFinite (AddChar L ℂ)
    have hcard_char : Fintype.card (AddChar L ℂ) = Fintype.card L := by
      have hc := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative L) ℂ
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_multiplicative] at hc
      exact (Fintype.card_congr eqv).trans hc
    have hbij : Function.Bijective (AddChar.FiniteField.stdAddChar L).mulShift :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.FiniteField.isPrimitive_stdAddChar L),
          hcard_char.symm⟩
    obtain ⟨a, rfl⟩ := hbij.2 ψ
    exact h a fun h0 ↦ hψ (h0 ▸ AddChar.mulShift_zero _)
  rw [← hall_nonprinc]
  constructor
  · intro hchars
    refine isPartialDifferenceSet_of_nonprincipal_addChar_quad hv_eq hk_eq
      (zero_notMem_projectiveCone O') (isNegClosed_projectiveCone O') fun ψ hψ ↦ ?_
    have hres := (hroot_poly (evalAddFinset ψ Ω)).mp (hchars ψ hψ)
    push_cast at hres ⊢; exact hres
  · intro hΩ ψ hψ
    have heq := evalAddFinset_sq_of_isPartialDifferenceSet hΩ
      (zero_notMem_projectiveCone O') (isNegClosed_projectiveCone O') hψ
    have hiff := hroot_poly (evalAddFinset ψ Ω)
    push_cast at heq hiff ⊢
    exact hiff.mpr heq

/-- Every projective `(n, m, h₁, h₂)` set `O` yields a **regular** `(q^m, (q - 1) * n, l, μ)`-PDS
`Ω = projectiveCone K V O` in `(V, +)`. -/
theorem isRegularPDS_cone_of_isProjectiveTwoIntersectionSet
    {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [Fintype V] [DecidableEq V]
    {n m h₁ h₂ q l μ : ℕ} (hq : Fintype.card K = q)
    {O : Set (ℙ K V)} (hO : IsProjectiveTwoIntersectionSet K V n m h₁ h₂ O)
    (hμ : (μ : ℤ) = ((q : ℤ) - 1) * n + ((q : ℤ) * h₁ - n) * ((q : ℤ) * h₂ - n))
    (hl : (l : ℤ) = (μ : ℤ) + (q : ℤ) * (h₁ + h₂) - 2 * n) :
    (projectiveCone K V O).IsRegularPDS (q ^ m) ((q - 1) * n) l μ := by
  rcases hO with ⟨hm, hne, hproper, hncard, hh⟩
  exact ⟨(isProjectiveTwoIntersectionSet_iff_isPartialDifferenceSet_cone hq hm hne hproper
      hncard hμ hl).mp ⟨hm, hne, hproper, hncard, hh⟩,
    zero_notMem_projectiveCone O, isNegClosed_projectiveCone O⟩

/-- Boundary counterexample to the converse of Lemma 1.1 when `O = ∅`: `projectiveCone` is `∅`,
which is a `(4, 0, 0, 0)`-PDS in `Fin 2 → ZMod 2`, yet `∅` is not a projective two-intersection
set because `O.Nonempty` fails. -/
theorem not_isProjectiveTwoIntersectionSet_empty :
    (projectiveCone (ZMod 2) (Fin 2 → ZMod 2)
        (∅ : Set (ℙ (ZMod 2) (Fin 2 → ZMod 2)))).IsPartialDifferenceSet 4 0 0 0 ∧
      ¬ IsProjectiveTwoIntersectionSet (ZMod 2) (Fin 2 → ZMod 2) 0 2 0 0 ∅ := by
  have hcone : projectiveCone (ZMod 2) (Fin 2 → ZMod 2) ∅ = ∅ := by ext v; simp
  refine ⟨?_, fun h ↦ Set.not_nonempty_empty h.2.1⟩
  rw [hcone]; exact ⟨by simp, by simp, fun _ _ ↦ ⟨fun hg ↦ by simp at hg, fun _ ↦ by
    simp [Finset.addDiffCount]⟩⟩

/-- Boundary counterexample to the converse of Lemma 1.1 when `O = Set.univ`: `projectiveCone` is
`(Fin 2 → ZMod 2) \ {0}`, which is a `(4, 3, 2, 3)`-PDS in `Fin 2 → ZMod 2`, yet `Set.univ` is
not a projective two-intersection set because `O ≠ Set.univ` fails. -/
theorem not_isProjectiveTwoIntersectionSet_univ :
    (projectiveCone (ZMod 2) (Fin 2 → ZMod 2)
        (Set.univ : Set (ℙ (ZMod 2) (Fin 2 → ZMod 2)))).IsPartialDifferenceSet 4 3 2 3 ∧
      ¬ IsProjectiveTwoIntersectionSet (ZMod 2) (Fin 2 → ZMod 2) 3 2 1 1 Set.univ := by
  have hcone : projectiveCone (ZMod 2) (Fin 2 → ZMod 2)
      (Set.univ : Set (ℙ (ZMod 2) (Fin 2 → ZMod 2))) = Finset.univ.erase 0 := by ext v; simp
  refine ⟨?_, fun h ↦ h.2.2.1 rfl⟩
  rw [hcone]; refine ⟨by simp, by decide, fun g hg0 ↦ ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩⟩
  · revert g; decide
  · exact False.elim (hg (Finset.mem_erase.mpr ⟨hg0, Finset.mem_univ g⟩))

end ProjectiveTwoIntersection

/-! ### 2. `(n, d)`-Arcs and Maximal `(n, d)`-Arcs in `PG(2, q)` -/

section ProjectiveArcs

/-- An *`(n, d)`-arc* in `PG(2, K) = ℙ K V` (`dim_K V = 3`, `n ≥ 2`, `d ≥ 1`) is a set `A` of `n`
projective points of which no `d + 1` points are collinear (every projective line `L ≤ V` of
dimension `2` meets `A` in at most `d` points). -/
def IsArc (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (n d : ℕ) (A : Set (ℙ K V)) : Prop :=
  Module.finrank K V = 3 ∧ 2 ≤ n ∧ 1 ≤ d ∧ A.ncard = n ∧
    ∀ L : Submodule K V, Module.finrank K L = 2 → (A ∩ {p : ℙ K V | p.submodule ≤ L}).ncard ≤ d

/-- Definitional unfolding of `IsArc`. -/
theorem isArc_def (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (n d : ℕ) (A : Set (ℙ K V)) :
    IsArc K V n d A = (Module.finrank K V = 3 ∧ 2 ≤ n ∧ 1 ≤ d ∧ A.ncard = n ∧
      ∀ L : Submodule K V, Module.finrank K L = 2 →
        (A ∩ {p : ℙ K V | p.submodule ≤ L}).ncard ≤ d) := by rfl

/-- Characterization of `IsArc`. -/
@[simp, grind =]
theorem isArc_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n d : ℕ} {A : Set (ℙ K V)} :
    IsArc K V n d A ↔ Module.finrank K V = 3 ∧ 2 ≤ n ∧ 1 ≤ d ∧ A.ncard = n ∧
      ∀ L : Submodule K V, Module.finrank K L = 2 →
        (A ∩ {p : ℙ K V | p.submodule ≤ L}).ncard ≤ d := by exact Iff.rfl

/-- An `(n, d)`-arc in `PG(2, q)` is *maximal* if `n = 1 + (q + 1) * (d - 1)`. -/
def IsMaximalArc (K V : Type*) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    (n d : ℕ) (A : Set (ℙ K V)) : Prop :=
  IsArc K V n d A ∧ n = 1 + (Fintype.card K + 1) * (d - 1)

/-- Definitional unfolding of `IsMaximalArc`. -/
theorem isMaximalArc_def (K V : Type*) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    (n d : ℕ) (A : Set (ℙ K V)) :
    IsMaximalArc K V n d A = (IsArc K V n d A ∧ n = 1 + (Fintype.card K + 1) * (d - 1)) := by rfl

/-- Characterization of `IsMaximalArc`. -/
@[simp, grind =]
theorem isMaximalArc_iff {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    {n d : ℕ} {A : Set (ℙ K V)} :
    IsMaximalArc K V n d A ↔ IsArc K V n d A ∧ n = 1 + (Fintype.card K + 1) * (d - 1) := by
  exact Iff.rfl

private theorem ncard_projectivization_eq {K W : Type*} [Field K] [Fintype K]
    [AddCommGroup W] [Module K W] [Module.Finite K W] {m : ℕ} (hm : Module.finrank K W = m) :
    (Set.univ : Set (ℙ K W)).ncard * (Fintype.card K - 1) = Fintype.card K ^ m - 1 := by
  have hcone := card_projectiveCone_eq (Set.univ : Set (ℙ K W))
  classical
  let _ : Finite W := Module.finite_of_finite K
  let _ : Fintype W := Fintype.ofFinite W
  have hcone_univ : projectiveCone K W (Set.univ : Set (ℙ K W)) = Finset.univ.erase 0 := by
    ext v; simp
  have hW_card : Fintype.card W = Fintype.card K ^ m := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K) (V := W),
      Nat.card_eq_fintype_card, hm]
  rw [hcone_univ, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hW_card,
    mul_comm] at hcone
  exact hcone.symm

private theorem ncard_projectivization_plane {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] (hm : Module.finrank K V = 3) :
    (Set.univ : Set (ℙ K V)).ncard = Fintype.card K ^ 2 + Fintype.card K + 1 := by
  have h := ncard_projectivization_eq hm
  set q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : 1 ≤ q := by omega
  have hfac : q ^ 3 - 1 = (q ^ 2 + q + 1) * (q - 1) := by
    zify [hq1, Nat.one_le_pow 3 q hq1]; ring
  rw [hfac] at h; exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) h

private theorem pencil_partition_of_point.{u₁, u₂} {K : Type u₁} {V : Type u₂} [Field K]
    [Fintype K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hm : Module.finrank K V = 3) (x : ℙ K V) (A : Set (ℙ K V)) :
    ∃ (ι : Type u₂) (_ : Fintype ι) (L : ι → Submodule K V),
      Fintype.card ι = Fintype.card K + 1 ∧ (∀ i, Module.finrank K (L i) = 2) ∧
      (∀ i, x.submodule ≤ L i) ∧ (∀ y : ℙ K V, y ≠ x → ∃ i : ι, y.submodule ≤ L i) ∧
      (A \ {x}).ncard = ∑ i : ι, ((A ∩ {p : ℙ K V | p.submodule ≤ L i}) \ {x}).ncard := by
  classical
  let _ : Finite (ℙ K V) := finite_projectivization inferInstance
  let _ : Fintype (ℙ K V) := Fintype.ofFinite (ℙ K V)
  let Q := V ⧸ x.submodule
  have hQ_dim : Module.finrank K Q = 2 := by
    have hadd := Submodule.finrank_quotient_add_finrank x.submodule
    rw [x.finrank_submodule, hm] at hadd
    change Module.finrank K Q + 1 = 3 at hadd; omega
  let _ : Finite (ℙ K Q) := finite_projectivization inferInstance
  let _ : Fintype (ℙ K Q) := Fintype.ofFinite (ℙ K Q)
  have hPQ_card : Fintype.card (ℙ K Q) = Fintype.card K + 1 := by
    have h := ncard_projectivization_eq hQ_dim
    rw [Set.ncard_univ, Nat.card_eq_fintype_card] at h
    set q := Fintype.card K
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    have hq1 : 1 ≤ q := by omega
    have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by zify [hq1, Nat.one_le_pow 2 q hq1]; ring
    rw [hfac] at h; exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) h
  obtain ⟨ℓ₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (ℙ K Q))
  let L : ℙ K Q → Submodule K V := fun ℓ ↦ ℓ.submodule.comap x.submodule.mkQ
  have hL_le (ℓ : ℙ K Q) : x.submodule ≤ L ℓ := fun v hv ↦ by
    change x.submodule.mkQ v ∈ ℓ.submodule
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero x.submodule).mpr hv]
    exact ℓ.submodule.zero_mem
  have hL_dim (ℓ : ℙ K Q) : Module.finrank K (L ℓ) = 2 := by
    have hker : LinearMap.ker (x.submodule.mkQ.domRestrict (L ℓ)) =
        x.submodule.comap (L ℓ).subtype := by ext ⟨v, hv⟩; simp
    have hrange : LinearMap.range (x.submodule.mkQ.domRestrict (L ℓ)) = ℓ.submodule := by
      ext q; simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
        Submodule.mem_comap, L]
      exact ⟨fun ⟨v, hvL, hq⟩ ↦ hq ▸ hvL, fun hq ↦ by
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective x.submodule q; exact ⟨v, hq, rfl⟩⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker (x.submodule.mkQ.domRestrict (L ℓ))
    rw [hrange, hker, ℓ.finrank_submodule] at hrk
    have heq : (x.submodule.comap (L ℓ).subtype).map (L ℓ).subtype = x.submodule := by
      ext v; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨hL_le ℓ hv, hv⟩⟩
    have hker_dim : Module.finrank K (x.submodule.comap (L ℓ).subtype) = 1 := by
      rw [← Submodule.finrank_map_subtype_eq (L ℓ) (x.submodule.comap (L ℓ).subtype), heq,
        x.finrank_submodule]
    rw [hker_dim] at hrk; omega
  have hrep_notMem {y : ℙ K V} (hy : y ≠ x) : y.rep ∉ x.submodule := fun hmem ↦ hy
    (Projectivization.submodule_injective (Submodule.eq_of_le_of_finrank_eq
      (by rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]; exact hmem)
      (y.finrank_submodule.trans x.finrank_submodule.symm)))
  let π : {y : ℙ K V // y ≠ x} → ℙ K Q := fun y ↦
    Projectivization.mk K (x.submodule.mkQ y.1.rep)
      (fun h0 ↦ hrep_notMem y.2 ((Submodule.Quotient.mk_eq_zero x.submodule).mp h0))
  have hπ_iff (y : {y : ℙ K V // y ≠ x}) (ℓ : ℙ K Q) : π y = ℓ ↔ y.1.submodule ≤ L ℓ := by
    have hsub1 : (π y).submodule ≤ ℓ.submodule ↔ y.1.submodule ≤ L ℓ := by
      conv_lhs => rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      conv_rhs => rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]
      rfl
    rw [← hsub1]
    exact ⟨fun h ↦ h ▸ le_rfl, fun hle ↦ Projectivization.submodule_injective
      (Submodule.eq_of_le_of_finrank_eq hle
        ((π y).finrank_submodule.trans ℓ.finrank_submodule.symm))⟩
  refine ⟨ℙ K Q, inferInstance, L, hPQ_card, hL_dim, hL_le,
    fun y hy ↦ ⟨π ⟨y, hy⟩, (hπ_iff ⟨y, hy⟩ (π ⟨y, hy⟩)).mp rfl⟩, ?_⟩
  let A' : Finset (ℙ K V) := (A \ {x}).toFinset
  rw [Set.ncard_eq_toFinset_card', Finset.card_eq_sum_card_fiberwise
    (f := fun y : ℙ K V ↦ if hy : y ≠ x then π ⟨y, hy⟩ else ℓ₀)
    (s := A') (t := (Finset.univ : Finset (ℙ K Q))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hset : ((A'.filter fun y : ℙ K V ↦
      (if hy : y ≠ x then π ⟨y, hy⟩ else ℓ₀) = ℓ) : Set (ℙ K V)) =
      (A ∩ {p : ℙ K V | p.submodule ≤ L ℓ}) \ {x} := by
    ext y; simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_toFinset, A', Set.mem_sdiff,
      Set.mem_singleton_iff, Set.mem_inter_iff]
    refine ⟨fun ⟨⟨hyA, hyx⟩, hπy⟩ ↦ ?_, fun ⟨⟨hyA, hyL⟩, hyx⟩ ↦ ?_⟩
    · split_ifs at hπy with hne
      · exact ⟨⟨hyA, (hπ_iff ⟨y, hyx⟩ ℓ).mp hπy⟩, hyx⟩
      · exact False.elim (hne hyx)
    · refine ⟨⟨hyA, hyx⟩, ?_⟩
      split_ifs with hne
      · exact (hπ_iff ⟨y, hyx⟩ ℓ).mpr hyL
      · exact False.elim (hne hyx)
  rw [← Set.ncard_coe_finset, hset]

/-- **Size bound for `(n, d)`-arcs**: every `(n, d)`-arc in `PG(2, q)` satisfies
`n ≤ 1 + (q + 1) * (d - 1)`. -/
theorem ncard_le_of_isArc {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {n d : ℕ} {A : Set (ℙ K V)} (hA : IsArc K V n d A) :
    n ≤ 1 + (Fintype.card K + 1) * (d - 1) := by
  let _ : Finite (ℙ K V) := finite_projectivization inferInstance
  rcases hA with ⟨hm, hn2, hd1, hncard, hline⟩
  obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite A)).mp (by omega)
  obtain ⟨ι, _, L, hι_card, hL_dim, hL_le, _, hpart⟩ := pencil_partition_of_point hm x A
  have hterm (i : ι) : ((A ∩ {p : ℙ K V | p.submodule ≤ L i}) \ {x}).ncard ≤ d - 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem
      (⟨hx, hL_le i⟩ : x ∈ A ∩ {p : ℙ K V | p.submodule ≤ L i})]
    have hle := hline (L i) (hL_dim i); omega
  have hsum_le : ∑ i : ι, ((A ∩ {p : ℙ K V | p.submodule ≤ L i}) \ {x}).ncard ≤
      (Fintype.card K + 1) * (d - 1) :=
    (Finset.sum_le_sum fun i _ ↦ hterm i).trans (by simp [hι_card])
  rw [← hpart, Set.ncard_sdiff_singleton_of_mem hx, hncard] at hsum_le; omega

/-- **Two-intersection property of maximal `(n, d)`-arcs**: every line `L` of `PG(2, q)` meets a
maximal `(n, d)`-arc `A` in either `0` or `d` points. -/
theorem ncard_inter_line_eq_zero_or_d_of_isMaximalArc {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {n d : ℕ} {A : Set (ℙ K V)} (hA : IsMaximalArc K V n d A)
    (L₀ : Submodule K V) (hL₀ : Module.finrank K L₀ = 2) :
    (A ∩ {p : ℙ K V | p.submodule ≤ L₀}).ncard = 0 ∨
      (A ∩ {p : ℙ K V | p.submodule ≤ L₀}).ncard = d := by
  let _ : Finite (ℙ K V) := finite_projectivization inferInstance
  by_cases hempty : (A ∩ {p : ℙ K V | p.submodule ≤ L₀}).Nonempty
  · right
    rcases hA with ⟨⟨hm, hn2, hd1, hncard, hline⟩, hn_max⟩
    obtain ⟨x, hxA, hxL₀⟩ := hempty
    obtain ⟨ι, _, L, hι_card, hL_dim, hL_le, hex_through, hpart⟩ :=
      pencil_partition_of_point hm x A
    have hdiff_card : (A \ {x}).ncard = (Fintype.card K + 1) * (d - 1) := by
      rw [Set.ncard_sdiff_singleton_of_mem hxA, hncard, hn_max]; omega
    have hterm_le (i : ι) : ((A ∩ {p : ℙ K V | p.submodule ≤ L i}) \ {x}).ncard ≤ d - 1 := by
      rw [Set.ncard_sdiff_singleton_of_mem
        (⟨hxA, hL_le i⟩ : x ∈ A ∩ {p : ℙ K V | p.submodule ≤ L i})]
      have hle := hline (L i) (hL_dim i); omega
    have hsum_eq :
        ∑ i : ι, ((A ∩ {p : ℙ K V | p.submodule ≤ L i}) \ {x}).ncard = ∑ _i : ι, (d - 1) := by
      rw [← hpart, hdiff_card, Finset.sum_const, Finset.card_univ, hι_card, smul_eq_mul]
    have hall_eq (i : ι) : ((A ∩ {p : ℙ K V | p.submodule ≤ L i}) \ {x}).ncard = d - 1 :=
      (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hterm_le j)).mp hsum_eq i (Finset.mem_univ i)
    have hex_line : ∃ i : ι, L i = L₀ := by
      obtain ⟨v, hvL₀, hvx⟩ : ∃ v : V, v ∈ L₀ ∧ v ∉ x.submodule := by
        by_contra hall; push Not at hall
        have hle := Submodule.finrank_mono (show L₀ ≤ x.submodule from hall)
        rw [hL₀, x.finrank_submodule] at hle; omega
      have hv0 : v ≠ 0 := fun h0 ↦ hvx (h0 ▸ x.submodule.zero_mem)
      let y := Projectivization.mk K v hv0
      have hyx : y ≠ x := fun hy ↦ hvx (hy ▸ Submodule.mem_span_singleton_self v)
      have hyL₀ : y.submodule ≤ L₀ := by
        rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]; exact hvL₀
      obtain ⟨i, hi⟩ := hex_through y hyx
      refine ⟨i, Submodule.eq_of_le_of_finrank_eq ?_ ((hL_dim i).trans hL₀.symm)⟩
      have hsup_eq : x.submodule ⊔ y.submodule = L i := by
        refine Submodule.eq_of_le_of_finrank_eq (sup_le (hL_le i) hi) ?_
        have hdisj : Disjoint x.submodule y.submodule := by
          rw [Submodule.disjoint_def]; intro u hux huy; by_contra hu0
          have hxu : Projectivization.mk K u hu0 = x := Projectivization.submodule_injective
            (Submodule.eq_of_le_of_finrank_eq
              (by rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
                  exact hux)
              ((Projectivization.mk K u hu0).finrank_submodule.trans
                x.finrank_submodule.symm))
          have hyu : Projectivization.mk K u hu0 = y := Projectivization.submodule_injective
            (Submodule.eq_of_le_of_finrank_eq
              (by rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
                  exact huy)
              ((Projectivization.mk K u hu0).finrank_submodule.trans
                y.finrank_submodule.symm))
          exact hyx (hyu.symm.trans hxu)
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq x.submodule y.submodule
        rw [hdisj.eq_bot, finrank_bot, add_zero, x.finrank_submodule, y.finrank_submodule] at hmod
        rw [hL_dim i]; omega
      exact hsup_eq ▸ sup_le hxL₀ hyL₀
    obtain ⟨i, rfl⟩ := hex_line
    have hi := hall_eq i
    rw [Set.ncard_sdiff_singleton_of_mem
      (⟨hxA, hL_le i⟩ : x ∈ A ∩ {p : ℙ K V | p.submodule ≤ L i})] at hi
    have hpos : 1 ≤ (A ∩ {p : ℙ K V | p.submodule ≤ L i}).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hxA, hL_le i⟩
    omega
  · left; rw [Set.not_nonempty_iff_eq_empty] at hempty; rw [hempty, Set.ncard_empty]

/-- Every maximal `(n, d)`-arc in `PG(2, q)` with `d ≤ q` is a projective `(n, 3, 0, d)` set. -/
theorem isProjectiveTwoIntersectionSet_of_isMaximalArc {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {n d : ℕ} {A : Set (ℙ K V)} (hA : IsMaximalArc K V n d A) (hdq : d ≤ Fintype.card K) :
    IsProjectiveTwoIntersectionSet K V n 3 0 d A := by
  let _ : Finite (ℙ K V) := finite_projectivization inferInstance
  rcases hA with ⟨⟨hm, hn2, hd1, hncard, hline⟩, hn_max⟩
  refine ⟨hm, (Set.ncard_pos (Set.toFinite A)).mp (by omega), ?_, hncard, fun H hH ↦ ?_⟩
  · intro huniv
    have huniv_card := ncard_projectivization_plane hm
    rw [← huniv, hncard] at huniv_card
    set q := Fintype.card K
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    have hle : n ≤ q ^ 2 := by
      rw [hn_max]; zify [show 1 ≤ d by omega, show 1 ≤ q by omega] at hdq ⊢; nlinarith
    omega
  · exact ncard_inter_line_eq_zero_or_d_of_isMaximalArc
      ⟨⟨hm, hn2, hd1, hncard, hline⟩, hn_max⟩ H (by simpa using hH)

/-- **Divisibility theorem for maximal `(n, d)`-arcs**: if `A` is a maximal `(n, d)`-arc in
`PG(2, q)` with `d ≤ q`, then `d ∣ q`. -/
theorem dvd_card_of_isMaximalArc {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {n d : ℕ} {A : Set (ℙ K V)} (hA : IsMaximalArc K V n d A) (hdq : d ≤ Fintype.card K) :
    d ∣ Fintype.card K := by
  have htwo := isProjectiveTwoIntersectionSet_of_isMaximalArc hA hdq
  rcases hA with ⟨⟨hm, hn2, hd1, hncard, hline⟩, hn_max⟩
  obtain ⟨z, hz⟩ : ∃ z : ℙ K V, z ∉ A := by
    by_contra hall; push Not at hall; exact htwo.2.2.1 (Set.eq_univ_of_forall hall)
  obtain ⟨ι, _, L, _, hL_dim, _, _, hpart⟩ := pencil_partition_of_point hm z A
  rw [Set.sdiff_singleton_eq_self hz, hncard] at hpart
  simp_rw [Set.sdiff_singleton_eq_self (fun hmem : z ∈ A ∩ _ ↦ hz hmem.1)] at hpart
  have hdvd_n : d ∣ n := by
    rw [hpart]; refine Finset.dvd_sum fun i _ ↦ ?_
    rcases ncard_inter_line_eq_zero_or_d_of_isMaximalArc
      ⟨⟨hm, hn2, hd1, hncard, hline⟩, hn_max⟩ (L i) (hL_dim i) with h0 | hd
    · rw [h0]; exact dvd_zero d
    · rw [hd]
  have hsum_eq : n + Fintype.card K = (Fintype.card K + 1) * d := by
    rw [hn_max]; zify [show 1 ≤ d by omega]; ring
  exact (Nat.dvd_add_iff_right hdvd_n).mpr (hsum_eq ▸ dvd_mul_left d _)

/-- Boundary counterexample at `d = q + 1` with `A = PG(2, 2)`: the whole Fano plane `Set.univ`
is a maximal `(7, 3)`-arc in `PG(2, 2)` (`q = 2, d = 3 = q + 1`), yet it is not a projective
`(7, 3, 0, 3)` set and `3 ∤ 2`. -/
theorem isMaximalArc_univ_fano :
    IsMaximalArc (ZMod 2) (Fin 3 → ZMod 2) 7 3
        (Set.univ : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) ∧
      ¬ IsProjectiveTwoIntersectionSet (ZMod 2) (Fin 3 → ZMod 2) 7 3 0 3 Set.univ ∧
      ¬ (3 ∣ Fintype.card (ZMod 2)) := by
  have hcard : (Set.univ : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))).ncard = 7 := by
    simpa using ncard_projectivization_plane (Module.finrank_pi (R := ZMod 2) (ι := Fin 3))
  refine ⟨⟨⟨by simp, by decide, by decide, hcard, fun L hL ↦ ?_⟩, by simp⟩,
    fun h ↦ h.2.2.1 rfl, by simp⟩
  rw [Set.univ_inter]
  let Lset : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)) :=
    {p : ℙ (ZMod 2) (Fin 3 → ZMod 2) | p.submodule ≤ L}
  have hL_cone : (projectiveCone (ZMod 2) (Fin 3 → ZMod 2) Lset).card = Lset.ncard := by
    rw [card_projectiveCone_eq]; simp
  let _ : Finite L := Module.finite_of_finite (ZMod 2)
  let _ : Fintype L := Fintype.ofFinite L
  have hL_card : Fintype.card L = 4 := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := L),
      Nat.card_eq_fintype_card, hL]; simp
  have hcone_eq : (projectiveCone (ZMod 2) (Fin 3 → ZMod 2) Lset).card = 3 := by
    have hbij : (projectiveCone (ZMod 2) (Fin 3 → ZMod 2) Lset).card =
        ((Finset.univ : Finset L).erase 0).card :=
      Finset.card_bij
        (fun v hv ↦ ⟨v, by
          obtain ⟨_, hmem⟩ := mem_projectiveCone_iff.mp hv
          rwa [Set.mem_ofPred_eq, Projectivization.submodule_mk,
            Submodule.span_singleton_le_iff_mem] at hmem⟩)
        (fun v hv ↦ Finset.mem_erase.mpr
          ⟨fun h0 ↦ (mem_projectiveCone_iff.mp hv).1 (congrArg Subtype.val h0), Finset.mem_univ _⟩)
        (fun _ _ _ _ heq ↦ congrArg Subtype.val heq)
        (fun ⟨w, hwL⟩ hw ↦ by
          have hw0 : w ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h0)
          refine ⟨w, mem_projectiveCone_iff.mpr ⟨hw0, ?_⟩, rfl⟩
          rwa [Set.mem_ofPred_eq, Projectivization.submodule_mk,
            Submodule.span_singleton_le_iff_mem])
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hL_card]
  rw [← hL_cone, hcone_eq]

end ProjectiveArcs

end Papers.arxiv_2407_15632
