module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schager, Michael Wallner, "A
   Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
   Catastrophes", arXiv:2406.16417 (v2), https://arxiv.org/abs/2406.16417, DOI:
   https://doi.org/10.4204/EPTCS.403.34. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import PaperLib.Combinatorics.LatticePath.Motzkin
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Simple Directed Lattice Paths and Motzkin Enumeration

Formalization of the simple directed lattice-path foundations of Florian Schager and Michael
Wallner, *A Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
Catastrophes* (`arXiv:2406.16417v2`, Sections 1–2): simple directed lattice walks, bridges,
meanders, excursions, generating series, and the canonical `Combinatorics.MotzkinPath` bridge
and first-return enumeration, proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_16417

private theorem sigma_subtype_ext {α β : Type*} {P : α → β → Prop}
    {u v : Σ x : α, { b : β // P x b }} (hx : u.1 = v.1) (hb : u.2.1 = v.2.1) : u = v := by
  rcases u with ⟨_, _, _⟩; rcases v with ⟨_, _, _⟩; dsimp at hx hb; subst hx hb; rfl

private theorem coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

/-! ### 1. Simple directed lattice walks, bridges, meanders, and excursions -/

/-- A simple directed lattice walk of length `n` with steps in a finite integer step set `S`. -/
@[ext]
structure LatticeWalk (S : Finset ℤ) (n : ℕ) : Type where
  /-- Sequence of `n` steps belonging to `S`. -/
  steps : Fin n → { s : ℤ // s ∈ S }

namespace LatticeWalk

variable {S : Finset ℤ} {n : ℕ}

/-- Equivalence between `LatticeWalk S n` and step functions `Fin n → { s : ℤ // s ∈ S }`. -/
def stepsEquiv (S : Finset ℤ) (n : ℕ) : LatticeWalk S n ≃ (Fin n → { s : ℤ // s ∈ S }) :=
  ⟨steps, fun f ↦ ⟨f⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem stepsEquiv_apply (w : LatticeWalk S n) : stepsEquiv S n w = w.steps := by rfl
@[simp] theorem stepsEquiv_symm_apply (f : Fin n → { s : ℤ // s ∈ S }) :
    ((stepsEquiv S n).symm f).steps = f := by rfl

instance instDecidableEq : DecidableEq (LatticeWalk S n) :=
  fun a b ↦ decidable_of_iff (a.steps = b.steps) LatticeWalk.ext_iff.symm

instance instFintype : Fintype (LatticeWalk S n) :=
  Fintype.ofEquiv (Fin n → { s : ℤ // s ∈ S }) (stepsEquiv S n).symm

/-- Empty lattice walk of length `0`. -/
def nil : LatticeWalk S 0 := ⟨Fin.elim0⟩
theorem nil_def : (nil : LatticeWalk S 0) = ⟨Fin.elim0⟩ := by rfl
theorem eq_nil (w : LatticeWalk S 0) : w = nil := by ext i; exact i.elim0

/-- Prepend a step `s` to the front of a lattice walk. -/
def cons (s : { s : ℤ // s ∈ S }) (w : LatticeWalk S n) : LatticeWalk S (n + 1) :=
  ⟨Fin.cons s w.steps⟩
theorem cons_def (s : { s : ℤ // s ∈ S }) (w : LatticeWalk S n) :
    cons s w = ⟨Fin.cons s w.steps⟩ := by rfl
@[simp] theorem steps_cons_zero (s : { s : ℤ // s ∈ S }) (w : LatticeWalk S n) :
    (cons s w).steps 0 = s := by rfl
@[simp] theorem steps_cons_succ (s : { s : ℤ // s ∈ S }) (w : LatticeWalk S n) (i : Fin n) :
    (cons s w).steps i.succ = w.steps i := by rfl

/-- Append a step `s` to the end of a lattice walk. -/
def snoc (w : LatticeWalk S n) (s : { s : ℤ // s ∈ S }) : LatticeWalk S (n + 1) :=
  ⟨Fin.snoc w.steps s⟩
theorem snoc_def (w : LatticeWalk S n) (s : { s : ℤ // s ∈ S }) :
    w.snoc s = ⟨Fin.snoc w.steps s⟩ := by rfl
@[simp] theorem steps_snoc_castSucc (w : LatticeWalk S n) (s : { s : ℤ // s ∈ S }) (i : Fin n) :
    (w.snoc s).steps i.castSucc = w.steps i := by simp [snoc_def]
@[simp] theorem steps_snoc_last (w : LatticeWalk S n) (s : { s : ℤ // s ∈ S }) :
    (w.snoc s).steps (Fin.last n) = s := by simp [snoc_def]

/-- Equivalence splitting a walk of length `n + 1` into its prefix of length `n` and last step. -/
def snocEquiv (S : Finset ℤ) (n : ℕ) :
    (LatticeWalk S n × { s : ℤ // s ∈ S }) ≃ LatticeWalk S (n + 1) where
  toFun p := p.1.snoc p.2
  invFun w := (⟨fun i ↦ w.steps i.castSucc⟩, w.steps (Fin.last n))
  left_inv p := by rcases p with ⟨w, s⟩; ext i <;> simp
  right_inv w := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp

/-- Altitude `y_k = ∑_{i < k} s_i` of a lattice walk after `k` steps, starting at `y_0 = 0`. -/
def altitude (w : LatticeWalk S n) (k : Fin (n + 1)) : ℤ :=
  ∑ i : Fin k.1, (w.steps (i.castLE (Nat.le_of_lt_succ k.2))).1
theorem altitude_def (w : LatticeWalk S n) (k : Fin (n + 1)) :
    w.altitude k = ∑ i : Fin k.1, (w.steps (i.castLE (Nat.le_of_lt_succ k.2))).1 := by rfl
@[simp] theorem altitude_zero (w : LatticeWalk S n) : w.altitude 0 = 0 := by
  rw [altitude_def]; change ∑ _ : Fin 0, _ = 0; simp
theorem altitude_succ (w : LatticeWalk S n) (t : Fin n) :
    w.altitude t.succ = w.altitude t.castSucc + (w.steps t).1 := by
  simp only [altitude_def, Fin.val_succ, Fin.val_castSucc]; rw [Fin.sum_univ_castSucc]; rfl
@[simp] theorem altitude_castSucc_add_step (w : LatticeWalk S n) (t : Fin n) :
    w.altitude t.castSucc + (w.steps t).1 = w.altitude t.succ := (w.altitude_succ t).symm
theorem altitude_cons_zero (s : { s : ℤ // s ∈ S }) (w : LatticeWalk S n) :
    (cons s w).altitude 0 = 0 := altitude_zero _
@[simp] theorem altitude_cons_succ (s : { s : ℤ // s ∈ S }) (w : LatticeWalk S n)
    (k : Fin (n + 1)) : (cons s w).altitude k.succ = s.1 + w.altitude k := by
  simp only [altitude_def, Fin.val_succ]; rw [Fin.sum_univ_succ]; rfl
@[simp] theorem altitude_snoc_castSucc (w : LatticeWalk S n) (s : { s : ℤ // s ∈ S })
    (k : Fin (n + 1)) : (w.snoc s).altitude k.castSucc = w.altitude k := by
  simp only [altitude_def, Fin.val_castSucc]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg Subtype.val (steps_snoc_castSucc w s (i.castLE (Nat.le_of_lt_succ k.2)))

/-- Final altitude `y_n` of a lattice walk of length `n`. -/
def finalAltitude (w : LatticeWalk S n) : ℤ := w.altitude (Fin.last n)
theorem finalAltitude_def (w : LatticeWalk S n) : w.finalAltitude = w.altitude (Fin.last n) := by
  rfl
@[simp] theorem altitude_snoc_last (w : LatticeWalk S n) (s : { s : ℤ // s ∈ S }) :
    (w.snoc s).altitude (Fin.last (n + 1)) = w.finalAltitude + s.1 := by
  change (w.snoc s).altitude (Fin.last n).succ = w.altitude (Fin.last n) + s.1
  rw [altitude_succ, altitude_snoc_castSucc, steps_snoc_last]
@[simp] theorem finalAltitude_nil : (nil : LatticeWalk S 0).finalAltitude = 0 := by
  simp [finalAltitude_def]
@[simp] theorem finalAltitude_cons (s : { s : ℤ // s ∈ S }) (w : LatticeWalk S n) :
    (cons s w).finalAltitude = s.1 + w.finalAltitude := altitude_cons_succ s w (Fin.last n)
@[simp] theorem finalAltitude_snoc (w : LatticeWalk S n) (s : { s : ℤ // s ∈ S }) :
    (w.snoc s).finalAltitude = w.finalAltitude + s.1 := altitude_snoc_last w s

/-- A lattice walk is a bridge if its final altitude is `0`. -/
def IsBridge (w : LatticeWalk S n) : Prop := w.finalAltitude = 0
@[simp] theorem isBridge_iff (w : LatticeWalk S n) : w.IsBridge ↔ w.finalAltitude = 0 := by rfl
instance instDecidableIsBridge (w : LatticeWalk S n) : Decidable w.IsBridge :=
  decidable_of_iff _ w.isBridge_iff.symm

/-- A lattice walk is a meander if all intermediate altitudes are non-negative. -/
def IsMeander (w : LatticeWalk S n) : Prop := ∀ k : Fin (n + 1), 0 ≤ w.altitude k
@[simp] theorem isMeander_iff (w : LatticeWalk S n) :
    w.IsMeander ↔ ∀ k : Fin (n + 1), 0 ≤ w.altitude k := by rfl
instance instDecidableIsMeander (w : LatticeWalk S n) : Decidable w.IsMeander :=
  decidable_of_iff _ w.isMeander_iff.symm
theorem IsMeander.finalAltitude_nonneg {w : LatticeWalk S n} (hw : w.IsMeander) :
    0 ≤ w.finalAltitude := hw (Fin.last n)

/-- A lattice walk is an excursion if it is both a bridge and a meander. -/
def IsExcursion (w : LatticeWalk S n) : Prop := w.IsBridge ∧ w.IsMeander
@[simp] theorem isExcursion_iff (w : LatticeWalk S n) :
    w.IsExcursion ↔ w.IsBridge ∧ w.IsMeander := by rfl
instance instDecidableIsExcursion (w : LatticeWalk S n) : Decidable w.IsExcursion :=
  decidable_of_iff _ w.isExcursion_iff.symm

end LatticeWalk

/-- Finite type of meanders of length `n` over step set `S` ending at altitude `k`. -/
abbrev MeanderAt (S : Finset ℤ) (n k : ℕ) : Type :=
  { w : LatticeWalk S n // w.IsMeander ∧ w.finalAltitude = (k : ℤ) }
/-- Finite type of meanders of length `n` over step set `S`. -/
abbrev Meander (S : Finset ℤ) (n : ℕ) : Type := { w : LatticeWalk S n // w.IsMeander }
/-- Finite type of excursions of length `n` over step set `S`. -/
abbrev Excursion (S : Finset ℤ) (n : ℕ) : Type := { w : LatticeWalk S n // w.IsExcursion }

/-- Canonical equivalence identifying excursions with meanders ending at altitude `0`. -/
def excursionEquivMeanderAtZero (S : Finset ℤ) (n : ℕ) : Excursion S n ≃ MeanderAt S n 0 :=
  ⟨fun w ↦ ⟨w.1, w.2.2, by simpa using w.2.1⟩, fun w ↦ ⟨w.1, by simpa using w.2.2, w.2.1⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] theorem excursionEquivMeanderAtZero_apply_coe {S : Finset ℤ} {n : ℕ} (w : Excursion S n) :
    (excursionEquivMeanderAtZero S n w).1 = w.1 := by rfl

/-- Fiber equivalence between `{ w : Meander S n // w.1.finalAltitude.toNat = k }` and
`MeanderAt S n k`. -/
def meanderFiberEquiv (S : Finset ℤ) (n k : ℕ) :
    { w : Meander S n // w.1.finalAltitude.toNat = k } ≃ MeanderAt S n k :=
  ⟨fun w ↦ ⟨w.1.1, w.1.2, by have := w.1.2.finalAltitude_nonneg; omega⟩,
    fun w ↦ ⟨⟨w.1, w.2.1⟩, by simp [w.2.2]⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Last-step (`snoc`) decomposition of meanders of length `n + 1` ending at altitude `k`. -/
def meanderAtSuccEquiv (S : Finset ℤ) (n k : ℕ) :
    MeanderAt S (n + 1) k ≃
      Σ s : { s : ℤ // s ∈ S.filter (fun s ↦ s ≤ (k : ℤ)) },
        MeanderAt S n ((k : ℤ) - s.1).toNat where
  toFun w :=
    let p := (LatticeWalk.snocEquiv S n).symm w.1
    have hsnoc : p.1.snoc p.2 = w.1 := (LatticeWalk.snocEquiv S n).apply_symm_apply w.1
    have hm : p.1.IsMeander := fun t ↦ by
      have ht := w.2.1 t.castSucc; rwa [← hsnoc, LatticeWalk.altitude_snoc_castSucc] at ht
    have hfin : p.1.finalAltitude + p.2.1 = (k : ℤ) := by
      have hf := w.2.2; rwa [← hsnoc, LatticeWalk.finalAltitude_snoc] at hf
    have hsle : p.2.1 ≤ (k : ℤ) := by have := hm.finalAltitude_nonneg; omega
    ⟨⟨p.2.1, Finset.mem_filter.mpr ⟨p.2.2, hsle⟩⟩, ⟨p.1, hm, by dsimp only; omega⟩⟩
  invFun := fun ⟨s, w₀⟩ ↦
    have hs := Finset.mem_filter.mp s.2
    ⟨w₀.1.snoc ⟨s.1, hs.1⟩,
      fun t ↦ Fin.lastCases
        (by rw [LatticeWalk.altitude_snoc_last, w₀.2.2]; dsimp only; have := hs.2; omega)
        (fun i ↦ by rw [LatticeWalk.altitude_snoc_castSucc]; exact w₀.2.1 i) t,
      by rw [LatticeWalk.finalAltitude_snoc, w₀.2.2]; dsimp only; have := hs.2; omega⟩
  left_inv w := Subtype.ext ((LatticeWalk.snocEquiv S n).apply_symm_apply w.1)
  right_inv := fun ⟨⟨s, hs⟩, ⟨w₀, _, _⟩⟩ ↦
    let hp := (LatticeWalk.snocEquiv S n).symm_apply_apply (w₀, ⟨s, (Finset.mem_filter.mp hs).1⟩)
    sigma_subtype_ext (Subtype.ext (congrArg (fun q ↦ q.2.1) hp)) (congrArg Prod.fst hp)

@[simp] theorem card_meanderAt_zero (S : Finset ℤ) (k : ℕ) :
    Fintype.card (MeanderAt S 0 k) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    exact Fintype.card_eq_one_iff.mpr ⟨⟨LatticeWalk.nil, fun t ↦ by fin_cases t; simp, by simp⟩,
      fun w ↦ Subtype.ext (LatticeWalk.eq_nil w.1)⟩
  · refine Fintype.card_eq_zero_iff.mpr ⟨fun w ↦ hk ?_⟩
    have h := w.2.2; rw [LatticeWalk.eq_nil w.1, LatticeWalk.finalAltitude_nil] at h; omega

theorem card_meanderAt_succ (S : Finset ℤ) (n k : ℕ) :
    Fintype.card (MeanderAt S (n + 1) k) =
      ∑ s ∈ S.filter (fun s ↦ s ≤ (k : ℤ)), Fintype.card (MeanderAt S n ((k : ℤ) - s).toNat) := by
  rw [Fintype.card_congr (meanderAtSuccEquiv S n k), Fintype.card_sigma]
  exact Finset.sum_coe_sort _ fun s ↦ Fintype.card (MeanderAt S n ((k : ℤ) - s).toNat)

/-- Final-altitude polynomial `∑_{w ∈ Meander S n} u^{y_n(w)}` of length-`n` meanders. -/
noncomputable def meanderPoly (R : Type*) [CommSemiring R] (S : Finset ℤ) (n : ℕ) :
    Polynomial R := ∑ w : Meander S n, Polynomial.X ^ w.1.finalAltitude.toNat
theorem meanderPoly_def (R : Type*) [CommSemiring R] (S : Finset ℤ) (n : ℕ) :
    meanderPoly R S n = ∑ w : Meander S n, Polynomial.X ^ w.1.finalAltitude.toNat := by rfl
@[simp] theorem coeff_meanderPoly (R : Type*) [CommSemiring R] (S : Finset ℤ) (n k : ℕ) :
    (meanderPoly R S n).coeff k = (Fintype.card (MeanderAt S n k) : R) := by
  rw [meanderPoly_def, coeff_finset_sum]; simp only [Polynomial.coeff_X_pow]
  have hsum : (∑ x : Meander S n, if k = x.1.finalAltitude.toNat then (1 : R) else 0) =
      ∑ x : Meander S n, if x.1.finalAltitude.toNat = k then (1 : R) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [eq_comm]
  rw [hsum, Finset.sum_boole (R := R), ← Fintype.card_subtype,
    Fintype.card_congr (meanderFiberEquiv S n k)]

/-- Bivariate generating series `M(z, u) ∈ R[u]⟦z⟧` of meanders. -/
noncomputable def meanderBivarSeries (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    PowerSeries (Polynomial R) := PowerSeries.mk (meanderPoly R S)
theorem meanderBivarSeries_def (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    meanderBivarSeries R S = PowerSeries.mk (meanderPoly R S) := by rfl
@[simp] theorem coeff_meanderBivarSeries (R : Type*) [CommSemiring R] (S : Finset ℤ) (n : ℕ) :
    PowerSeries.coeff n (meanderBivarSeries R S) = meanderPoly R S n := by
  simp [meanderBivarSeries_def]

/-- Univariate generating series `M(z, 1) ∈ R⟦z⟧` of all meanders regardless of final altitude. -/
noncomputable def meanderTotalSeries (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    PowerSeries R := PowerSeries.mk fun n ↦ (Fintype.card (Meander S n) : R)
theorem meanderTotalSeries_def (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    meanderTotalSeries R S = PowerSeries.mk fun n ↦ (Fintype.card (Meander S n) : R) := by rfl
@[simp] theorem coeff_meanderTotalSeries (R : Type*) [CommSemiring R] (S : Finset ℤ) (n : ℕ) :
    PowerSeries.coeff n (meanderTotalSeries R S) = (Fintype.card (Meander S n) : R) := by
  simp [meanderTotalSeries_def]
theorem meanderTotalSeries_eq_map_eval_one (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    meanderTotalSeries R S = (meanderBivarSeries R S).map (Polynomial.evalRingHom 1) := by
  ext n; simp [meanderPoly_def, map_sum]

/-- Univariate generating series `E(z) = M(z, 0) ∈ R⟦z⟧` of excursions. -/
noncomputable def excursionSeries (R : Type*) [CommSemiring R] (S : Finset ℤ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (Fintype.card (Excursion S n) : R)
theorem excursionSeries_def (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    excursionSeries R S = PowerSeries.mk fun n ↦ (Fintype.card (Excursion S n) : R) := by rfl
@[simp] theorem coeff_excursionSeries (R : Type*) [CommSemiring R] (S : Finset ℤ) (n : ℕ) :
    PowerSeries.coeff n (excursionSeries R S) = (Fintype.card (Excursion S n) : R) := by
  simp [excursionSeries_def]
theorem excursionSeries_eq_map_constantCoeff (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    excursionSeries R S = (meanderBivarSeries R S).map Polynomial.constantCoeff := by
  ext n; simp [Polynomial.constantCoeff_apply, Fintype.card_congr (excursionEquivMeanderAtZero S n)]

/-! ### 2. Canonical Motzkin bridge and first-return decomposition -/

/-- Step set `{-1, 0, 1}` of classical Motzkin paths. -/
def motzkinStepSet : Finset ℤ := {-1, 0, 1}
theorem motzkinStepSet_def : motzkinStepSet = ({-1, 0, 1} : Finset ℤ) := by rfl
@[simp] theorem mem_motzkinStepSet (s : ℤ) : s ∈ motzkinStepSet ↔ s = -1 ∨ s = 0 ∨ s = 1 := by
  simp [motzkinStepSet_def]

/-- Equivalence between `Combinatorics.MotzkinStep` and `{ s : ℤ // s ∈ motzkinStepSet }`. -/
def motzkinStepEquiv : Combinatorics.MotzkinStep ≃ { s : ℤ // s ∈ motzkinStepSet } where
  toFun | .up => ⟨1, by simp⟩ | .level => ⟨0, by simp⟩ | .down => ⟨-1, by simp⟩
  invFun s := if s.1 = 1 then .up else if s.1 = 0 then .level else .down
  left_inv s := by cases s <;> decide
  right_inv := fun ⟨s, hs⟩ ↦ by rcases (mem_motzkinStepSet s).mp hs with rfl | rfl | rfl <;> rfl

@[simp] theorem motzkinStepEquiv_up : (motzkinStepEquiv .up).1 = 1 := by rfl
@[simp] theorem motzkinStepEquiv_level : (motzkinStepEquiv .level).1 = 0 := by rfl
@[simp] theorem motzkinStepEquiv_down : (motzkinStepEquiv .down).1 = -1 := by rfl

/-- Construct a `Combinatorics.MotzkinPath` from a step sequence and a verified height profile. -/
def motzkinPathOfSteps {n j l : ℕ} (f : Fin n → Combinatorics.MotzkinStep)
    (h : Fin (n + 1) → ℕ) (h0 : h 0 = j) (hlast : h (Fin.last n) = l)
    (hstep : ∀ i : Fin n, (f i).nextHeight? (h i.castSucc) = some (h i.succ)) :
    Combinatorics.MotzkinPath n j l :=
  match n with
  | 0 => (h0.symm.trans hlast) ▸ .nil j
  | _ + 1 => .cons (f 0) (h0 ▸ hstep 0)
      (motzkinPathOfSteps (fun i ↦ f i.succ) (fun t ↦ h t.succ) rfl hlast (fun i ↦ hstep i.succ))

@[simp] theorem step_motzkinPathOfSteps {n j l : ℕ} (f : Fin n → Combinatorics.MotzkinStep)
    (h : Fin (n + 1) → ℕ) (h0 : h 0 = j) (hlast : h (Fin.last n) = l)
    (hstep : ∀ i : Fin n, (f i).nextHeight? (h i.castSucc) = some (h i.succ)) (i : Fin n) :
    (motzkinPathOfSteps f h h0 hlast hstep).step i = f i := by
  induction n generalizing j with
  | zero => exact i.elim0
  | succ _ ih =>
    exact Fin.cases rfl (fun r ↦ ih (fun t ↦ f t.succ) (fun t ↦ h t.succ) rfl hlast _ r) i

@[simp] theorem height_motzkinPathOfSteps {n j l : ℕ} (f : Fin n → Combinatorics.MotzkinStep)
    (h : Fin (n + 1) → ℕ) (h0 : h 0 = j) (hlast : h (Fin.last n) = l)
    (hstep : ∀ i : Fin n, (f i).nextHeight? (h i.castSucc) = some (h i.succ))
    (t : Fin (n + 1)) : (motzkinPathOfSteps f h h0 hlast hstep).height t = h t := by
  induction n generalizing j with
  | zero => obtain rfl := Fin.eq_zero t; obtain rfl := h0.symm.trans hlast; exact h0.symm
  | succ _ ih =>
    exact Fin.cases h0.symm (fun r ↦ ih (fun x ↦ f x.succ) (fun x ↦ h x.succ) rfl hlast _ r) t

private theorem motzkinStep_nextHeight?_iff_z {y y' : ℕ} {s : Combinatorics.MotzkinStep} :
    s.nextHeight? y = some y' ↔ (y' : ℤ) = (y : ℤ) + (motzkinStepEquiv s).1 := by
  cases s with
  | up => simp; omega
  | level => simp; omega
  | down => cases y with | zero => simp | succ _ => simp [eq_comm]

/-- Equivalence between Motzkin meanders at altitude `k` and `Combinatorics.MotzkinPath`. -/
def motzkinMeanderEquiv (n k : ℕ) :
    MeanderAt motzkinStepSet n k ≃ Combinatorics.MotzkinPath n 0 k where
  toFun w :=
    motzkinPathOfSteps (fun i ↦ motzkinStepEquiv.symm (w.1.steps i))
      (fun t ↦ (w.1.altitude t).toNat) (by simp)
      (by simp [← LatticeWalk.finalAltitude_def, w.2.2]) fun i ↦ by
        rw [motzkinStep_nextHeight?_iff_z, Equiv.apply_symm_apply]
        have := w.2.1 i.castSucc; have := w.2.1 i.succ; have := w.1.altitude_succ i; omega
  invFun ω :=
    let lw : LatticeWalk motzkinStepSet n := ⟨fun i ↦ motzkinStepEquiv (ω.step i)⟩
    have halt : ∀ t : Fin (n + 1), lw.altitude t = (ω.height t : ℤ) :=
      Fin.induction (by simp) fun i ih ↦ by
        rw [LatticeWalk.altitude_succ, ih]
        exact (motzkinStep_nextHeight?_iff_z.mp (ω.nextHeight?_height_castSucc i)).symm
    ⟨lw, fun t ↦ by rw [halt t]; positivity, by rw [LatticeWalk.finalAltitude_def, halt]; simp⟩
  left_inv w := by ext i; simp
  right_inv ω := Combinatorics.MotzkinPath.step_injective (funext fun i ↦ by simp)

@[simp] theorem step_motzkinMeanderEquiv {n k : ℕ} (w : MeanderAt motzkinStepSet n k) (i : Fin n) :
    (motzkinMeanderEquiv n k w).step i = motzkinStepEquiv.symm (w.1.steps i) := by
  simp [motzkinMeanderEquiv]

/-- Equivalence between Motzkin excursions of length `n` and `Combinatorics.MotzkinPath n 0 0`. -/
def motzkinExcursionEquiv (n : ℕ) :
    Excursion motzkinStepSet n ≃ Combinatorics.MotzkinPath n 0 0 :=
  (excursionEquivMeanderAtZero motzkinStepSet n).trans (motzkinMeanderEquiv n 0)

private def firstZeroIdx : ∀ {n j : ℕ}, Combinatorics.MotzkinPath n (j + 1) 0 → Fin n
  | 0, _, ω => nomatch ω
  | _ + 1, 0, .cons .down _ _ => 0
  | _ + 1, _ + 1, .cons .down hst tail => (firstZeroIdx ((Option.some.inj hst) ▸ tail)).succ
  | _ + 1, _, .cons .level hst tail => (firstZeroIdx ((Option.some.inj hst) ▸ tail)).succ
  | _ + 1, _, .cons .up hst tail => (firstZeroIdx ((Option.some.inj hst) ▸ tail)).succ

private theorem firstZeroIdx_spec {n j : ℕ} (ω : Combinatorics.MotzkinPath n (j + 1) 0) :
    ω.height (firstZeroIdx ω).succ = 0 ∧
      ∀ t : Fin (n + 1), t.1 ≤ (firstZeroIdx ω).1 → 1 ≤ ω.height t := by
  induction n generalizing j with
  | zero => nomatch ω
  | succ m ih =>
    cases ω with
    | @cons _ _ k _ s hs tail =>
      cases s with
      | down =>
        cases j with
        | zero =>
          obtain rfl := Option.some.inj hs
          refine ⟨?_, fun t ht ↦ ?_⟩
          · change (Combinatorics.MotzkinPath.cons .down hs tail).height (0 : Fin (m + 1)).succ = 0
            rw [Combinatorics.MotzkinPath.height_cons_succ, tail.height_zero]
          · obtain rfl : t = 0 := Fin.ext (by simpa [firstZeroIdx] using ht)
            simp
        | succ _ =>
          obtain rfl := Option.some.inj hs
          exact ⟨by simpa [firstZeroIdx] using (ih tail).1,
            Fin.cases (by simp) fun r hr ↦ (ih tail).2 r (by simpa [firstZeroIdx] using hr)⟩
      | level | up =>
        obtain rfl := Option.some.inj hs
        exact ⟨by simpa [firstZeroIdx] using (ih tail).1,
          Fin.cases (by simp) fun r hr ↦ (ih tail).2 r (by simpa [firstZeroIdx] using hr)⟩

private def motzkinFromOneZeroSplit {n : ℕ} (τ : Combinatorics.MotzkinPath n 1 0) (k : Fin n)
    (hk0 : τ.height k.succ = 0) (hkpos : ∀ t : Fin (n + 1), t.1 ≤ k.1 → 1 ≤ τ.height t) :
    Combinatorics.MotzkinPath k.1 0 0 × Combinatorics.MotzkinPath (n - 1 - k.1) 0 0 :=
  have hklt : k.1 < n := k.2
  have hk_prev : τ.height k.castSucc = 1 := by
    have hge := hkpos k.castSucc (le_refl _)
    have hst := motzkinStep_nextHeight?_iff_z.mp (τ.nextHeight?_height_castSucc k)
    rcases (mem_motzkinStepSet _).mp (motzkinStepEquiv (τ.step k)).2 with h | h | h <;> omega
  (motzkinPathOfSteps (fun i ↦ τ.step ⟨i.1, by have := i.2; omega⟩)
    (fun t ↦ τ.height ⟨t.1, by have := t.2; omega⟩ - 1)
    (by rw [show (⟨(0 : Fin (k.1 + 1)).1, _⟩ : Fin (n + 1)) = 0 from rfl, τ.height_zero])
    (by rw [show (⟨(Fin.last k.1).1, _⟩ : Fin (n + 1)) = k.castSucc from rfl, hk_prev])
    (fun i ↦ by
      have hi := i.2
      rw [motzkinStep_nextHeight?_iff_z]
      have h1 := hkpos ⟨i.1, by omega⟩ (Nat.le_of_lt hi)
      have h2 := hkpos ⟨i.1 + 1, by omega⟩ hi
      have hst :=
        motzkinStep_nextHeight?_iff_z.mp (τ.nextHeight?_height_castSucc ⟨i.1, by omega⟩)
      simp at hst ⊢; omega),
   motzkinPathOfSteps (fun i ↦ τ.step ⟨k.1 + 1 + i.1, by have := i.2; omega⟩)
    (fun t ↦ τ.height ⟨k.1 + 1 + t.1, by have := t.2; omega⟩)
    (by
      rw [show (⟨k.1 + 1 + (0 : Fin _).1, _⟩ : Fin (n + 1)) = k.succ from Fin.ext (by simp), hk0])
    (by
      rw [show (⟨k.1 + 1 + (Fin.last _).1, _⟩ : Fin (n + 1)) = Fin.last n from
        Fin.ext (by simp; omega), τ.height_last])
    (fun i ↦ by
      have hi := i.2
      rw [show (⟨k.1 + 1 + i.succ.1, by omega⟩ : Fin (n + 1)) =
        (⟨k.1 + 1 + i.1, by omega⟩ : Fin n).succ from Fin.ext (by dsimp; omega)]
      exact τ.nextHeight?_height_castSucc ⟨k.1 + 1 + i.1, by omega⟩))

/-- Decomposition of a Motzkin path from height `1` to `0` at its first visit to height `0`. -/
def motzkinFromOneZeroEquiv (n : ℕ) :
    Combinatorics.MotzkinPath n 1 0 ≃
      Σ k : Fin n,
        Combinatorics.MotzkinPath k.1 0 0 × Combinatorics.MotzkinPath (n - 1 - k.1) 0 0 where
  toFun τ :=
    let k := firstZeroIdx (j := 0) τ
    let hsp := firstZeroIdx_spec (j := 0) τ
    ⟨k, motzkinFromOneZeroSplit τ k hsp.1 hsp.2⟩
  invFun := fun ⟨k, ω₁, ω₂⟩ ↦
    motzkinPathOfSteps
      (fun i ↦ if hlt : i.1 < k.1 then ω₁.step ⟨i.1, hlt⟩
        else if heq : i.1 = k.1 then .down
        else ω₂.step ⟨i.1 - 1 - k.1, by have := k.2; have := i.2; omega⟩)
      (fun t ↦ if hle : t.1 ≤ k.1 then ω₁.height ⟨t.1, Nat.lt_succ_of_le hle⟩ + 1
        else ω₂.height ⟨t.1 - 1 - k.1, by have := k.2; have := t.2; omega⟩)
      (by simp)
      (by
        have hnot : ¬ (Fin.last n).1 ≤ k.1 := Nat.not_le_of_gt k.2
        simp only [hnot, ↓reduceDIte]
        rw [show (⟨(Fin.last n).1 - 1 - k.1, _⟩ : Fin (n - 1 - k.1 + 1)) = Fin.last _ from rfl,
          ω₂.height_last])
      (fun i ↦ by
        have hklt := k.2; have hi := i.2; rw [motzkinStep_nextHeight?_iff_z]
        by_cases hlt : i.1 < k.1
        · have h1 : i.1 ≤ k.1 := Nat.le_of_lt hlt; have h2 : i.1 + 1 ≤ k.1 := hlt
          simp only [Fin.val_castSucc, Fin.val_succ, hlt, h1, h2, ↓reduceDIte]
          have hst :=
            motzkinStep_nextHeight?_iff_z.mp (ω₁.nextHeight?_height_castSucc ⟨i.1, hlt⟩)
          simp at hst ⊢; omega
        · by_cases heq : i.1 = k.1
          · simp only [Fin.val_castSucc, Fin.val_succ, heq, lt_self_iff_false, le_refl,
              Nat.not_le.mpr (Nat.lt_succ_self k.1), ↓reduceDIte]
            rw [motzkinStepEquiv_down,
              show (⟨k.1, _⟩ : Fin (k.1 + 1)) = Fin.last k.1 from rfl,
              ω₁.height_last,
              show (⟨k.1 + 1 - 1 - k.1, _⟩ : Fin _) = 0 from Fin.ext (by simp),
              ω₂.height_zero]
            omega
          · have h1 : ¬ i.1 ≤ k.1 := by omega
            have h2 : ¬ i.1 + 1 ≤ k.1 := by omega
            simp only [Fin.val_castSucc, Fin.val_succ, hlt, heq, h1, h2, ↓reduceDIte]
            rw [show (⟨i.1 + 1 - 1 - k.1, by omega⟩ : Fin _) =
              (⟨i.1 - 1 - k.1, by omega⟩ : Fin (n - 1 - k.1)).succ from
                Fin.ext (by simp; omega)]
            exact motzkinStep_nextHeight?_iff_z.mp
              (ω₂.nextHeight?_height_castSucc ⟨i.1 - 1 - k.1, by omega⟩))
  left_inv τ := by
    apply Combinatorics.MotzkinPath.step_injective; ext i; dsimp only
    rw [step_motzkinPathOfSteps]
    set k := firstZeroIdx (j := 0) τ
    have hk0 : τ.height k.succ = 0 := (firstZeroIdx_spec (j := 0) τ).1
    have hkpos := (firstZeroIdx_spec (j := 0) τ).2
    split_ifs with hlt heq
    · simp [motzkinFromOneZeroSplit]
    · rw [Fin.ext heq]
      have hge := hkpos k.castSucc (le_refl _)
      have hst := motzkinStep_nextHeight?_iff_z.mp (τ.nextHeight?_height_castSucc k)
      cases hs : τ.step k <;> simp_all <;> omega
    · simp only [motzkinFromOneZeroSplit, step_motzkinPathOfSteps]
      congr 1; exact Fin.ext (by simp; omega)
  right_inv := fun ⟨k, ω₁, ω₂⟩ ↦ by
    dsimp only; set τ := motzkinPathOfSteps _ _ _ _ _
    have hk0 := (firstZeroIdx_spec (j := 0) τ).1
    have hkpos := (firstZeroIdx_spec (j := 0) τ).2
    have hk_eq : firstZeroIdx (j := 0) τ = k := Fin.ext (le_antisymm
      (by by_contra hgt; have h1 := hkpos k.succ (by simp; omega)
          rw [height_motzkinPathOfSteps] at h1
          have hnot : ¬ k.succ.1 ≤ k.1 := by simp
          simp only [hnot, ↓reduceDIte] at h1
          rw [show (⟨k.succ.1 - 1 - k.1, _⟩ : Fin _) = 0 from Fin.ext (by simp),
            ω₂.height_zero] at h1
          omega)
      (by by_contra hlt; rw [height_motzkinPathOfSteps] at hk0
          have hle : ((firstZeroIdx (j := 0) τ).succ).1 ≤ k.1 := by simp; omega
          simp only [hle, ↓reduceDIte] at hk0; omega))
    have hsplit : ∀ (k' : Fin n) (hk' : k = k')
        (hk0' : τ.height k'.succ = 0)
        (hkpos' : ∀ t : Fin (n + 1), t.1 ≤ k'.1 → 1 ≤ τ.height t),
        (⟨k', motzkinFromOneZeroSplit τ k' hk0' hkpos'⟩ :
          Σ r : Fin n,
            Combinatorics.MotzkinPath r.1 0 0 × Combinatorics.MotzkinPath (n - 1 - r.1) 0 0) =
          ⟨k, ω₁, ω₂⟩ := by
      rintro _ rfl hk0' hkpos'
      refine congrArg (Sigma.mk k) (Prod.ext ?_ ?_)
      · refine Combinatorics.MotzkinPath.step_injective (funext fun i ↦ ?_)
        simp only [motzkinFromOneZeroSplit, step_motzkinPathOfSteps, τ, i.2, ↓reduceDIte]
      · refine Combinatorics.MotzkinPath.step_injective (funext fun i ↦ ?_)
        simp only [motzkinFromOneZeroSplit, step_motzkinPathOfSteps, τ]
        have h1 : ¬ k.1 + 1 + i.1 < k.1 := by omega
        have h2 : ¬ k.1 + 1 + i.1 = k.1 := by omega
        simp only [h1, h2, ↓reduceDIte]; congr 1; exact Fin.ext (by simp)
    exact hsplit (firstZeroIdx (j := 0) τ) hk_eq.symm _ _

/-- First-return decomposition of `Combinatorics.MotzkinPath (n + 1) 0 0`. -/
def motzkinFirstReturnEquiv (n : ℕ) :
    Combinatorics.MotzkinPath (n + 1) 0 0 ≃
      Combinatorics.MotzkinPath n 0 0 ⊕
        Σ k : Fin n,
          Combinatorics.MotzkinPath k.1 0 0 × Combinatorics.MotzkinPath (n - 1 - k.1) 0 0 :=
  (Combinatorics.MotzkinPath.equivSuccLeft n 0 0).trans <|
    (Equiv.sumComm _ _).trans <|
      Equiv.sumCongr (Equiv.sumEmpty _ Empty) (motzkinFromOneZeroEquiv n)

@[simp] theorem card_motzkinPath_zero (n : ℕ) :
    Fintype.card (Combinatorics.MotzkinPath n 0 0) = Nat.motzkin n := by
  let f : ℕ → ℕ := fun m ↦ Fintype.card (Combinatorics.MotzkinPath m 0 0)
  have h0 : f 0 = 1 := Fintype.card_eq_one_iff.mpr ⟨.nil 0, fun ω ↦ by cases ω; rfl⟩
  have hstep : ∀ m : ℕ, f (m + 1) = f m + ∑ k : Fin m, f k.1 * f (m - 1 - k.1) := fun m ↦ by
    dsimp [f]; rw [Fintype.card_congr (motzkinFirstReturnEquiv m), Fintype.card_sum,
      Fintype.card_sigma]; simp [Fintype.card_prod]
  refine Nat.eq_motzkin_of_rec (f := f) h0 (by rw [hstep 0, h0]; simp) (fun m ↦ ?_) n
  rw [hstep (m + 1)]; simp only [Nat.add_sub_cancel]
  exact congrArg (f (m + 1) + ·) (Fin.sum_univ_eq_sum_range (fun k ↦ f k * f (m - k)) (m + 1))

@[simp] theorem card_excursion_motzkin (n : ℕ) :
    Fintype.card (Excursion motzkinStepSet n) = Nat.motzkin n := by
  rw [Fintype.card_congr (motzkinExcursionEquiv n), card_motzkinPath_zero]

@[simp] theorem excursionSeries_motzkin (R : Type*) [CommSemiring R] :
    excursionSeries R motzkinStepSet = PowerSeries.motzkinSeries R := by
  ext n; simp [PowerSeries.coeff_motzkinSeries]

end Papers.arxiv_2406_16417
