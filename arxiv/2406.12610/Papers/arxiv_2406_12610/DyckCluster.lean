module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Cerbai, Anders Claesson, Bruce E.
   Sagan, "Modified difference ascent sequences and Fishburn structures", arXiv:2406.12610,
   https://arxiv.org/abs/2406.12610, DOI: https://doi.org/10.1016/j.disc.2025.114719. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cluster Generating Functions for Factor-Avoiding Dyck Paths

This module formalizes the cluster-method generating functions and Proposition 8.4 from Section 8
of Giulio Cerbai, Anders Claesson, and Bruce E. Sagan, *Modified difference ascent sequences and
Fishburn structures* (`arXiv:2406.12610`, DOI: `10.1016/j.disc.2025.114719`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_12610.dduFactor`, `dduPositions`, `dduCount`: contiguous occurrences of
  the factor `D D U^{d+1}` in a `DyckWord` and their non-self-overlap (`dduPositions_disjoint`).
* `Papers.arxiv_2406_12610.PSeries`, `QSeries`, `PSeriesAtNegOne`, `QSeriesAtNegOne`: bivariate
  formal power series `P_d(q, x)` and `Q_d(q, x)` in `PowerSeries (Polynomial ℚ)`, their
  specializations at `q = -1` in `PowerSeries ℚ`, and their defining functional equations.
* `Papers.arxiv_2406_12610.dyck_marked_ogf_eq_QSeries`, `dyck_dduFactor_distrib`,
  `dyck_avoiding_dduFactor_ogf`, `coeff_QSeriesAtNegOne`: cluster-method proof of Proposition 8.4
  and specialization at `q = -1` for `D D U^{d+1}`-avoiding Dyck paths.

## Source correspondence

* Section 8 (`\label{Q_0}`, `mda.tex` lines 3030–3128): `PSeries_zero_eq`, `PSeries_pos_eq`,
  `one_sub_X_mul_PSeries_zero_mul_QSeries`, `one_sub_inner_mul_QSeries_pos`,
  `dyck_marked_ogf_eq_QSeries`.
* Proposition 8.4 (`\label{factor_distrib}`, `mda.tex` lines 3130–3139):
  `dyck_dduFactor_distrib`, `dyck_avoiding_dduFactor_ogf`, `coeff_QSeriesAtNegOne`.
-/

public section

namespace Papers.arxiv_2406_12610

/-! ### Contiguous `D D U^{d+1}` factors in Dyck words -/

/-- The forbidden contiguous step factor `D D U^{d+1}` of length `d + 3`. -/
def dduFactor (d : ℕ) : List DyckStep :=
  DyckStep.D :: DyckStep.D :: List.replicate (d + 1) DyckStep.U

theorem dduFactor_def (d : ℕ) :
    dduFactor d = DyckStep.D :: DyckStep.D :: List.replicate (d + 1) DyckStep.U := by rfl

@[simp, grind =]
theorem length_dduFactor (d : ℕ) : (dduFactor d).length = d + 3 := by simp [dduFactor]

/-- Starting indices of contiguous `D D U^{d+1}` factors in a `DyckStep` list. -/
def dduPositions (d : ℕ) (w : List DyckStep) : Finset ℕ :=
  (Finset.range w.length).filter fun i ↦
    i + (d + 3) ≤ w.length ∧ (w.drop i).take (d + 3) = dduFactor d

theorem dduPositions_def (d : ℕ) (w : List DyckStep) :
    dduPositions d w = (Finset.range w.length).filter fun i ↦
      i + (d + 3) ≤ w.length ∧ (w.drop i).take (d + 3) = dduFactor d := by rfl

@[simp, grind =]
theorem mem_dduPositions {d i : ℕ} {w : List DyckStep} :
    i ∈ dduPositions d w ↔ i + (d + 3) ≤ w.length ∧ (w.drop i).take (d + 3) = dduFactor d := by
  simp only [dduPositions, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

private lemma getElem?_of_mem_dduPositions {d i k : ℕ} {w : List DyckStep}
    (hi : i ∈ dduPositions d w) (hk : k < d + 3) : w[i + k]? = (dduFactor d)[k]? := by
  have h1 := congrArg (fun l : List DyckStep ↦ l[k]?) (mem_dduPositions.mp hi).2
  simpa [List.getElem?_take, List.getElem?_drop, hk] using h1

/-- Distinct occurrences of `D D U^{d+1}` in any `DyckStep` word are pairwise disjoint. -/
theorem dduPositions_disjoint {d i j : ℕ} {w : List DyckStep}
    (hi : i ∈ dduPositions d w) (hj : j ∈ dduPositions d w) (hij : i < j) :
    i + (d + 3) ≤ j := by
  by_contra hlt
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with rfl | hij2
  · have hEq := (getElem?_of_mem_dduPositions hi (k := 2) (by omega)).symm.trans
      (getElem?_of_mem_dduPositions hj (k := 1) (by omega))
    simp [dduFactor] at hEq
  · have hU := getElem?_of_mem_dduPositions hi (k := j - i) (by omega)
    have hD := getElem?_of_mem_dduPositions hj (k := 0) (by omega)
    rw [show i + (j - i) = j by omega] at hU
    rw [Nat.add_zero] at hD
    have hEq := hU.symm.trans hD
    obtain ⟨m, hm⟩ : ∃ m, j - i = m + 2 := ⟨j - i - 2, by omega⟩
    have hm' : m < d + 1 := by omega
    simp [hm, dduFactor, hm'] at hEq

/-- Number of contiguous `D D U^{d+1}` factors in a Dyck word `ρ`. -/
def dduCount (d : ℕ) (ρ : DyckWord) : ℕ := (dduPositions d ρ.toList).card

theorem dduCount_def (d : ℕ) (ρ : DyckWord) :
    dduCount d ρ = (dduPositions d ρ.toList).card := by rfl

@[simp, grind =]
theorem dduCount_eq_zero_iff (d : ℕ) (ρ : DyckWord) :
    dduCount d ρ = 0 ↔ ¬ dduFactor d <:+: ρ.toList := by
  rw [dduCount, Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
  refine not_congr ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨s, t, hst⟩ ↦ ?_⟩
  · obtain ⟨_, heq⟩ := mem_dduPositions.mp hi
    refine ⟨ρ.toList.take i, ρ.toList.drop (i + (d + 3)), ?_⟩
    calc ρ.toList.take i ++ dduFactor d ++ ρ.toList.drop (i + (d + 3))
        = ρ.toList.take i ++ ((ρ.toList.drop i).take (d + 3) ++
            (ρ.toList.drop i).drop (d + 3)) := by rw [heq, List.drop_drop, List.append_assoc]
      _ = ρ.toList := by rw [List.take_append_drop, List.take_append_drop]
  · refine ⟨s.length, mem_dduPositions.mpr ⟨by rw [← hst]; simp, ?_⟩⟩
    rw [← hst, List.append_assoc, List.drop_left,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

/-- Any Dyck word of semilength at most `d + 2` has zero `D D U^{d+1}` factors. -/
theorem dduCount_eq_zero_of_semilength_le {d : ℕ} {ρ : DyckWord}
    (h : ρ.semilength ≤ d + 2) : dduCount d ρ = 0 := by
  rw [dduCount_eq_zero_iff]
  rintro ⟨s, t, hst⟩
  have hpref := ρ.count_D_le_count_U (s.length + 2)
  have htake : ρ.toList.take (s.length + 2) = s ++ [DyckStep.D, DyckStep.D] := by
    rw [← hst, List.append_assoc, List.take_append]; simp [dduFactor]
  rw [htake] at hpref
  simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
    reduceCtorEq, beq_iff_eq, ite_true, ite_false] at hpref
  have hsemi : ρ.semilength = (s ++ dduFactor d ++ t).count DyckStep.U := by
    rw [DyckWord.semilength, ← hst]
  simp only [dduFactor, List.count_append, List.count_cons, List.count_replicate,
    beq_self_eq_true, reduceCtorEq, beq_iff_eq, ite_true, ite_false] at hsemi
  omega

/-- Finite type of Dyck words of semilength `n` avoiding `D D U^{d+1}`. -/
instance instFintypeDyckAvoiding (d n : ℕ) :
    Fintype {ρ : DyckWord // ρ.semilength = n ∧ ¬ dduFactor d <:+: ρ.toList} :=
  Fintype.ofEquiv
    {ρ : {p : DyckWord // p.semilength = n} // ¬ dduFactor d <:+: ρ.1.toList}
    { toFun := fun ⟨⟨ρ, h1⟩, h2⟩ ↦ ⟨ρ, h1, h2⟩
      invFun := fun ⟨ρ, h1, h2⟩ ↦ ⟨⟨ρ, h1⟩, h2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-! ### Guarded fixed points and bivariate series `PSeries` and `QSeries` -/

private def IsGuarded {R : Type*} [CommRing R] (F : PowerSeries R → PowerSeries R) : Prop :=
  ∀ (n : ℕ) (f g : PowerSeries R),
    (∀ k < n, PowerSeries.coeff k f = PowerSeries.coeff k g) →
      PowerSeries.coeff n (F f) = PowerSeries.coeff n (F g)

private lemma coeff_pow_congr_le {R : Type*} [CommRing R] {f g : PowerSeries R} {r : ℕ}
    (hfg : ∀ k ≤ r, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    ∀ (m k : ℕ), k ≤ r → PowerSeries.coeff k (f ^ m) = PowerSeries.coeff k (g ^ m)
  | 0, _, _ => by simp
  | m + 1, k, hk => by
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [Finset.mem_antidiagonal] at hp
      rw [coeff_pow_congr_le hfg m p.1 (by omega), hfg p.2 (by omega)]

private lemma isGuarded_term {R : Type*} [CommRing R] (c : PowerSeries R) {s : ℕ}
    (hs : 1 ≤ s) (m : ℕ) :
    IsGuarded (fun f : PowerSeries R ↦ c * PowerSeries.X ^ s * f ^ m) := by
  intro n f g hfg
  dsimp only
  have hcomm : ∀ φ : PowerSeries R, c * PowerSeries.X ^ s * φ ^ m =
      PowerSeries.X ^ s * (c * φ ^ m) := fun _ ↦ by ring
  rw [hcomm f, hcomm g, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs with hsn
  · rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun p hp ↦ by
      have hp' := Finset.mem_antidiagonal.mp hp
      rw [coeff_pow_congr_le (fun k hk ↦ hfg k (by omega)) m p.2 (le_refl p.2)]
  · rfl

private noncomputable def guardedFix {R : Type*} [CommRing R]
    (F : PowerSeries R → PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n (F^[n + 1] 0)

private lemma guardedFix_iter_stable {R : Type*} [CommRing R]
    {F : PowerSeries R → PowerSeries R} (hF : IsGuarded F) :
    ∀ (n m : ℕ), n < m →
      PowerSeries.coeff n (F^[m] 0) = PowerSeries.coeff n (F^[n + 1] 0)
  | 0, _ + 1, _ => by
    rw [Function.iterate_succ_apply', Function.iterate_one]; exact hF 0 _ _ (by simp)
  | n + 1, m + 1, _ => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hF (n + 1) _ _ fun k hk ↦ by
      rw [guardedFix_iter_stable hF k m (by omega),
        guardedFix_iter_stable hF k (n + 1) (by omega)]

private lemma guardedFix_eq {R : Type*} [CommRing R] {F : PowerSeries R → PowerSeries R}
    (hF : IsGuarded F) : guardedFix F = F (guardedFix F) := by
  ext n
  have hstep : PowerSeries.coeff n (F (guardedFix F)) = PowerSeries.coeff n (F (F^[n] 0)) :=
    hF n _ _ fun k hk ↦ by rw [guardedFix, PowerSeries.coeff_mk, ← guardedFix_iter_stable hF k n hk]
  rw [hstep, ← Function.iterate_succ_apply' F n 0, guardedFix, PowerSeries.coeff_mk]

private lemma guardedFix_unique {R : Type*} [CommRing R] {F : PowerSeries R → PowerSeries R}
    (hF : IsGuarded F) {f : PowerSeries R} (hf : f = F f) : f = guardedFix F := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih => rw [hf, guardedFix_eq hF]; exact hF n f (guardedFix F) ih

private lemma isGuarded_quad_add {R : Type*} [CommRing R] (c : PowerSeries R) {s : ℕ}
    (hs : 1 ≤ s) (m : ℕ) :
    IsGuarded (fun f : PowerSeries R ↦
      1 + PowerSeries.X * f ^ 2 + c * PowerSeries.X ^ s * f ^ m) := by
  intro n f g hfg
  have h1 := isGuarded_term (1 : PowerSeries R) (le_refl 1) 2 n f g hfg
  have h2 := isGuarded_term c hs m n f g hfg
  simp only [pow_one, one_mul] at h1
  simp only [map_add, h1, h2]

/-- The auxiliary cluster generating series `P_d(q, x)` in `PowerSeries (Polynomial ℚ)`,
where `Polynomial.X` represents `q` and `PowerSeries.X` represents `x`. -/
noncomputable def PSeries (d : ℕ) : PowerSeries (Polynomial ℚ) :=
  if d = 0 then
    guardedFix fun f ↦ 1 + PowerSeries.X * f ^ 2 +
      PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 * f ^ 2
  else
    guardedFix fun f ↦ 1 + PowerSeries.X * f ^ 2 +
      PowerSeries.C Polynomial.X * PowerSeries.X ^ (d + 1) * f ^ d

/-- Functional equation `P_0(q, x) = 1 + x P_0(q, x)^2 + q x^2 P_0(q, x)^2`. -/
theorem PSeries_zero_eq :
    PSeries 0 = 1 + PowerSeries.X * PSeries 0 ^ 2 +
      PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 * PSeries 0 ^ 2 := by
  simpa [PSeries] using guardedFix_eq (isGuarded_quad_add _ (by decide : 1 ≤ 2) 2)

/-- Uniqueness of the formal power series solution to the `P_0(q, x)` equation. -/
theorem PSeries_zero_unique {f : PowerSeries (Polynomial ℚ)}
    (hf : f = 1 + PowerSeries.X * f ^ 2 +
      PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 * f ^ 2) : f = PSeries 0 := by
  simpa [PSeries] using guardedFix_unique (isGuarded_quad_add _ (by decide : 1 ≤ 2) 2) hf

/-- Functional equation `P_d(q, x) = 1 + x P_d(q, x)^2 + q x^{d+1} P_d(q, x)^d` for `1 ≤ d`. -/
theorem PSeries_pos_eq {d : ℕ} (hd : 1 ≤ d) :
    PSeries d = 1 + PowerSeries.X * PSeries d ^ 2 +
      PowerSeries.C Polynomial.X * PowerSeries.X ^ (d + 1) * PSeries d ^ d := by
  have hd0 : d ≠ 0 := by omega
  simpa [PSeries, hd0] using guardedFix_eq (isGuarded_quad_add _ (by omega : 1 ≤ d + 1) d)

/-- Uniqueness of the formal power series solution to the `P_d(q, x)` equation for `1 ≤ d`. -/
theorem PSeries_pos_unique {d : ℕ} (hd : 1 ≤ d) {f : PowerSeries (Polynomial ℚ)}
    (hf : f = 1 + PowerSeries.X * f ^ 2 +
      PowerSeries.C Polynomial.X * PowerSeries.X ^ (d + 1) * f ^ d) : f = PSeries d := by
  have hd0 : d ≠ 0 := by omega
  simpa [PSeries, hd0] using guardedFix_unique (isGuarded_quad_add _ (by omega : 1 ≤ d + 1) d) hf

@[simp, grind =]
theorem constantCoeff_PSeries (d : ℕ) : PowerSeries.constantCoeff (PSeries d) = 1 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simpa using congrArg PowerSeries.constantCoeff PSeries_zero_eq
  · simpa [Nat.pos_of_ne_zero hd] using
      congrArg PowerSeries.constantCoeff (PSeries_pos_eq (Nat.pos_of_ne_zero hd))

private lemma isUnit_one_sub_X_mul {R : Type*} [CommRing R] (g : PowerSeries R) :
    IsUnit (1 - PowerSeries.X * g) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simp

private lemma map_ringInverse_of_isUnit {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {u : R} (hu : IsUnit u) : φ (Ring.inverse u) = Ring.inverse (φ u) := by
  have h1 : φ u * φ (Ring.inverse u) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel u hu, map_one]
  have h2 := Ring.inverse_mul_cancel (φ u) (hu.map φ)
  calc φ (Ring.inverse u)
      = Ring.inverse (φ u) * (φ u * φ (Ring.inverse u)) := by rw [← mul_assoc, h2, one_mul]
    _ = Ring.inverse (φ u) := by rw [h1, mul_one]

/-- The cluster generating series `Q_d(q, x)` in `PowerSeries (Polynomial ℚ)`. -/
noncomputable def QSeries (d : ℕ) : PowerSeries (Polynomial ℚ) :=
  if d = 0 then Ring.inverse (1 - PowerSeries.X * PSeries 0)
  else Ring.inverse (1 - PowerSeries.X * Ring.inverse (1 - PowerSeries.X * PSeries d))

theorem QSeries_def (d : ℕ) :
    QSeries d = if d = 0 then Ring.inverse (1 - PowerSeries.X * PSeries 0)
      else Ring.inverse (1 - PowerSeries.X * Ring.inverse (1 - PowerSeries.X * PSeries d)) := by
  rfl

/-- Multiplicative functional equation `(1 - x P_0(q, x)) Q_0(q, x) = 1`. -/
theorem one_sub_X_mul_PSeries_zero_mul_QSeries :
    (1 - PowerSeries.X * PSeries 0) * QSeries 0 = 1 := by
  simpa [QSeries] using Ring.mul_inverse_cancel _ (isUnit_one_sub_X_mul (PSeries 0))

/-- Multiplicative functional equation `(1 - x / (1 - x P_d(q, x))) Q_d(q, x) = 1` for `1 ≤ d`. -/
theorem one_sub_inner_mul_QSeries_pos {d : ℕ} (hd : 1 ≤ d) :
    (1 - PowerSeries.X * Ring.inverse (1 - PowerSeries.X * PSeries d)) * QSeries d = 1 := by
  have hd0 : d ≠ 0 := by omega
  simpa [QSeries, hd0] using Ring.mul_inverse_cancel _
    (isUnit_one_sub_X_mul (Ring.inverse (1 - PowerSeries.X * PSeries d)))

/-- Specialization `P_d(-1, x)` of `P_d(q, x)` at `q = -1` in `PowerSeries ℚ`. -/
noncomputable def PSeriesAtNegOne (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.map (Polynomial.aeval (-1 : ℚ)).toRingHom (PSeries d)

theorem PSeriesAtNegOne_def (d : ℕ) :
    PSeriesAtNegOne d = PowerSeries.map (Polynomial.aeval (-1 : ℚ)).toRingHom (PSeries d) := by
  rfl

@[simp, grind =]
theorem constantCoeff_PSeriesAtNegOne (d : ℕ) :
    PowerSeries.constantCoeff (PSeriesAtNegOne d) = 1 := by
  rw [PSeriesAtNegOne_def, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_PSeries, map_one]

/-- Functional equation `P_0(-1, x) = 1 + x P_0(-1, x)^2 - x^2 P_0(-1, x)^2`. -/
theorem PSeriesAtNegOne_zero_eq :
    PSeriesAtNegOne 0 =
      1 + PowerSeries.X * PSeriesAtNegOne 0 ^ 2 - PowerSeries.X ^ 2 * PSeriesAtNegOne 0 ^ 2 := by
  have h := congrArg (PowerSeries.map (Polynomial.aeval (-1 : ℚ)).toRingHom) PSeries_zero_eq
  rw [map_add, map_add, map_one, map_mul, map_mul, map_mul, map_pow, map_pow,
    PowerSeries.map_X, PowerSeries.map_C] at h
  have haev : (Polynomial.aeval (-1 : ℚ)).toRingHom (Polynomial.X : Polynomial ℚ) = (-1 : ℚ) := by
    simp
  rw [haev] at h
  change PSeriesAtNegOne 0 =
      1 + PowerSeries.X * PSeriesAtNegOne 0 ^ 2 +
        PowerSeries.C (-1 : ℚ) * PowerSeries.X ^ 2 * PSeriesAtNegOne 0 ^ 2 at h
  rw [show PowerSeries.C (-1 : ℚ) = -(1 : PowerSeries ℚ) by rw [map_neg, map_one]] at h
  exact h.trans (by ring)

/-- Functional equation `P_d(-1, x) = 1 + x P_d(-1, x)^2 - x^{d+1} P_d(-1, x)^d` for `1 ≤ d`. -/
theorem PSeriesAtNegOne_pos_eq {d : ℕ} (hd : 1 ≤ d) :
    PSeriesAtNegOne d =
      1 + PowerSeries.X * PSeriesAtNegOne d ^ 2 -
        PowerSeries.X ^ (d + 1) * PSeriesAtNegOne d ^ d := by
  have h := congrArg (PowerSeries.map (Polynomial.aeval (-1 : ℚ)).toRingHom) (PSeries_pos_eq hd)
  rw [map_add, map_add, map_one, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
    PowerSeries.map_X, PowerSeries.map_C] at h
  have haev : (Polynomial.aeval (-1 : ℚ)).toRingHom (Polynomial.X : Polynomial ℚ) = (-1 : ℚ) := by
    simp
  rw [haev] at h
  change PSeriesAtNegOne d =
      1 + PowerSeries.X * PSeriesAtNegOne d ^ 2 +
        PowerSeries.C (-1 : ℚ) * PowerSeries.X ^ (d + 1) * PSeriesAtNegOne d ^ d at h
  rw [show PowerSeries.C (-1 : ℚ) = -(1 : PowerSeries ℚ) by rw [map_neg, map_one]] at h
  exact h.trans (by ring)

/-- Specialization `Q_d(-1, x)` of `Q_d(q, x)` at `q = -1` in `PowerSeries ℚ`. -/
noncomputable def QSeriesAtNegOne (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.map (Polynomial.aeval (-1 : ℚ)).toRingHom (QSeries d)

theorem QSeriesAtNegOne_def (d : ℕ) :
    QSeriesAtNegOne d = PowerSeries.map (Polynomial.aeval (-1 : ℚ)).toRingHom (QSeries d) := by
  rfl

/-- Multiplicative functional equation `(1 - x P_0(-1, x)) Q_0(-1, x) = 1`. -/
theorem one_sub_X_mul_PSeriesAtNegOne_zero_mul_QSeriesAtNegOne :
    (1 - PowerSeries.X * PSeriesAtNegOne 0) * QSeriesAtNegOne 0 = 1 := by
  have h := congrArg (PowerSeries.map (Polynomial.aeval (-1 : ℚ)).toRingHom)
    one_sub_X_mul_PSeries_zero_mul_QSeries
  simpa only [← PSeriesAtNegOne_def, ← QSeriesAtNegOne_def, map_mul, map_sub, map_one,
    PowerSeries.map_X] using h

/-- Multiplicative functional equation `(1 - x / (1 - x P_d(-1, x))) Q_d(-1, x) = 1` for `1 ≤ d`. -/
theorem one_sub_inner_mul_QSeriesAtNegOne_pos {d : ℕ} (hd : 1 ≤ d) :
    (1 - PowerSeries.X * Ring.inverse (1 - PowerSeries.X * PSeriesAtNegOne d)) *
      QSeriesAtNegOne d = 1 := by
  let φ : PowerSeries (Polynomial ℚ) →+* PowerSeries ℚ :=
    PowerSeries.map (Polynomial.aeval (-1 : ℚ)).toRingHom
  have hinv : φ (Ring.inverse (1 - PowerSeries.X * PSeries d)) =
      Ring.inverse (1 - PowerSeries.X * PSeriesAtNegOne d) := by
    rw [map_ringInverse_of_isUnit φ (isUnit_one_sub_X_mul (PSeries d))]
    simp [φ, PSeriesAtNegOne]
  have h := congrArg φ (one_sub_inner_mul_QSeries_pos hd)
  rw [map_mul, map_sub, map_one, map_mul, PowerSeries.map_X, hinv] at h
  exact h

/-! ### Cluster encodings and marked Dyck path bijection -/

private inductive ClusterStep | U | D | M deriving DecidableEq

private def stepDelta (d : ℕ) : ClusterStep → ℤ
  | .U => 1 | .D => -1 | .M => (d : ℤ) - 1

private def stepXWeight (d : ℕ) : ClusterStep → ℕ
  | .U => 1 | .D => 0 | .M => d + 1

private def expandStep (d : ℕ) : ClusterStep → List DyckStep
  | .U => [.U] | .D => [.D] | .M => dduFactor d

private def expandWord (d : ℕ) (w : List ClusterStep) : List DyckStep :=
  w.flatMap (expandStep d)

private def xWeight (d : ℕ) : List ClusterStep → ℕ
  | [] => 0 | s :: w => stepXWeight d s + xWeight d w

private def qWeight : List ClusterStep → ℕ
  | [] => 0 | .M :: w => 1 + qWeight w | .U :: w => qWeight w | .D :: w => qWeight w

private def shiftFinset (k : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.map ⟨(· + k), add_left_injective k⟩

private def markedPositions (d : ℕ) : List ClusterStep → Finset ℕ
  | [] => ∅
  | .M :: w => insert 0 (shiftFinset (d + 3) (markedPositions d w))
  | .U :: w => shiftFinset 1 (markedPositions d w)
  | .D :: w => shiftFinset 1 (markedPositions d w)

private def endHeight (d : ℕ) : ℤ → List ClusterStep → ℤ
  | h, [] => h | h, s :: w => endHeight d (h + stepDelta d s) w

private def AllNonneg (d : ℕ) : ℤ → List ClusterStep → Bool
  | h, [] => decide (0 ≤ h)
  | h, s :: w => decide (0 ≤ h) && AllNonneg d (h + stepDelta d s) w

private def MarkedGeTwo (d : ℕ) : ℤ → List ClusterStep → Bool
  | _, [] => true
  | h, .M :: w => decide (2 ≤ h) && MarkedGeTwo d (h + stepDelta d .M) w
  | h, .U :: w => MarkedGeTwo d (h + stepDelta d .U) w
  | h, .D :: w => MarkedGeTwo d (h + stepDelta d .D) w

private def dyckDelta : DyckStep → ℤ | .U => 1 | .D => -1

private def dyckEnd : ℤ → List DyckStep → ℤ
  | h, [] => h | h, s :: u => dyckEnd (h + dyckDelta s) u

private def dyckNonneg : ℤ → List DyckStep → Bool
  | h, [] => decide (0 ≤ h)
  | h, s :: u => decide (0 ≤ h) && dyckNonneg (h + dyckDelta s) u

private lemma dyckEnd_eq (h : ℤ) : ∀ u : List DyckStep,
    dyckEnd h u = h + u.count .U - u.count .D
  | [] => by simp [dyckEnd]
  | .U :: u => by simp [dyckEnd, dyckDelta, dyckEnd_eq]; ring
  | .D :: u => by simp [dyckEnd, dyckDelta, dyckEnd_eq]; ring

private lemma dyckNonneg_iff : ∀ (u : List DyckStep) (h : ℤ),
    dyckNonneg h u = true ↔ ∀ i ≤ u.length, 0 ≤ h + (u.take i).count .U - (u.take i).count .D
  | [], h => by
    simp only [dyckNonneg, decide_eq_true_eq, List.length_nil, Nat.le_zero]
    exact ⟨fun hh i hi ↦ by subst hi; simpa, fun H ↦ by simpa using H 0 rfl⟩
  | s :: u, h => by
    simp only [dyckNonneg, Bool.and_eq_true, decide_eq_true_eq, dyckNonneg_iff u]
    refine ⟨fun ⟨hh, hu⟩ i hi ↦ ?_, fun H ↦ ⟨by simpa using H 0 (Nat.zero_le _), fun j hj ↦ ?_⟩⟩
    · rcases i with _ | j
      · simpa using hh
      · have hj := hu j (by simpa using hi)
        cases s <;> simp [dyckDelta] at hj ⊢ <;> omega
    · have hj' := H (j + 1) (by simpa using hj)
      cases s <;> simp [dyckDelta] at hj' ⊢ <;> omega

private lemma isDyckList_iff (u : List DyckStep) :
    (u.count .U = u.count .D ∧ ∀ i, (u.take i).count .D ≤ (u.take i).count .U) ↔
      dyckNonneg 0 u = true ∧ dyckEnd 0 u = 0 := by
  rw [dyckNonneg_iff, dyckEnd_eq]
  refine ⟨fun ⟨heq, hle⟩ ↦ ⟨fun i _ ↦ by have := hle i; omega, by omega⟩, fun ⟨hnn, hend⟩ ↦ ?_⟩
  refine ⟨by omega, fun i ↦ ?_⟩
  by_cases hi : i ≤ u.length
  · have := hnn i hi; omega
  · rw [List.take_of_length_le (by omega)]; omega

private lemma dyckEnd_append (u₁ u₂ : List DyckStep) (h : ℤ) :
    dyckEnd h (u₁ ++ u₂) = dyckEnd (dyckEnd h u₁) u₂ := by
  induction u₁ generalizing h with
  | nil => rfl
  | cons s u₁ ih => exact ih (h + dyckDelta s)

private lemma dyckNonneg_U_rep : ∀ (m : ℕ) (u : List DyckStep) (h : ℤ),
    dyckNonneg h (List.replicate m .U ++ u) = (decide (0 ≤ h) && dyckNonneg (h + m) u)
  | 0, u, h => by
    simp only [List.replicate_zero, List.nil_append, Nat.cast_zero, add_zero]
    cases u <;> simp [dyckNonneg]
  | m + 1, u, h => by
    simp only [List.replicate_succ, List.cons_append, dyckNonneg, dyckDelta,
      dyckNonneg_U_rep m u (h + 1)]
    by_cases hh : 0 ≤ h
    · have hh1 : 0 ≤ h + 1 := by omega
      have heq : h + 1 + (m : ℤ) = h + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      simp [hh, hh1, heq]
    · simp [hh]

private lemma expandWord_cons (d : ℕ) (s : ClusterStep) (w : List ClusterStep) :
    expandWord d (s :: w) = expandStep d s ++ expandWord d w := rfl

private lemma expandWord_props (d : ℕ) : ∀ (w : List ClusterStep) (h : ℤ),
    dyckEnd h (expandWord d w) = endHeight d h w ∧
      dyckNonneg h (expandWord d w) = (AllNonneg d h w && MarkedGeTwo d h w) ∧
      (expandWord d w).count .U = xWeight d w
  | [], h => by simp [expandWord, endHeight, AllNonneg, MarkedGeTwo, dyckEnd, dyckNonneg, xWeight]
  | .U :: w, h => by
    obtain ⟨e1, e2, e3⟩ := expandWord_props d w (h + 1)
    rw [expandWord_cons, expandStep, List.singleton_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [dyckEnd, dyckDelta, e1, endHeight, stepDelta]
    · rw [dyckNonneg, dyckDelta, e2, AllNonneg, MarkedGeTwo, stepDelta, Bool.and_assoc]
    · simp [e3, xWeight, stepXWeight, Nat.add_comm]
  | .D :: w, h => by
    obtain ⟨e1, e2, e3⟩ := expandWord_props d w (h - 1)
    rw [expandWord_cons, expandStep, List.singleton_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [dyckEnd, dyckDelta, show h + (-1 : ℤ) = h - 1 by ring, e1, endHeight, stepDelta]; rfl
    · rw [dyckNonneg, dyckDelta, show h + (-1 : ℤ) = h - 1 by ring, e2, AllNonneg, MarkedGeTwo,
        stepDelta, Bool.and_assoc]; rfl
    · simp [e3, xWeight, stepXWeight]
  | .M :: w, h => by
    obtain ⟨e1, e2, e3⟩ := expandWord_props d w (h + ((d : ℤ) - 1))
    rw [expandWord_cons, expandStep, dduFactor]
    refine ⟨?_, ?_, ?_⟩
    · have hcU : (List.replicate (d + 1) DyckStep.U).count .U = d + 1 := by simp
      have hcD : (List.replicate (d + 1) DyckStep.U).count .D = 0 := by
        rw [List.count_replicate]; rfl
      have hrep : dyckEnd (h + -1 + -1) (List.replicate (d + 1) DyckStep.U) =
          h + -1 + -1 + ((d + 1 : ℕ) : ℤ) := by
        rw [dyckEnd_eq, hcU, hcD, Nat.cast_zero, sub_zero]
      rw [List.cons_append, List.cons_append, dyckEnd, dyckDelta, dyckEnd, dyckDelta,
        dyckEnd_append, hrep,
        show h + -1 + -1 + ((d + 1 : ℕ) : ℤ) = h + ((d : ℤ) - 1) by push_cast; ring, e1,
        endHeight, stepDelta]
    · rw [List.cons_append, List.cons_append, dyckNonneg, dyckDelta, dyckNonneg, dyckDelta,
        dyckNonneg_U_rep]
      have heq : h + -1 + -1 + ((d + 1 : ℕ) : ℤ) = h + ((d : ℤ) - 1) := by push_cast; ring
      rw [heq, e2, AllNonneg, MarkedGeTwo, stepDelta]
      by_cases h2 : 2 ≤ h
      · have h0 : 0 ≤ h := by omega
        have h1 : 0 ≤ h + -1 := by omega
        have h0' : 0 ≤ h + -1 + -1 := by omega
        simp [h2, h0, h1, h0']
      · have hnot : ¬ (0 ≤ h + -1 + -1) := by omega
        simp [h2, hnot]
    · simp [List.count_append, e3, xWeight, stepXWeight]

private lemma card_markedPositions (d : ℕ) : ∀ w : List ClusterStep,
    (markedPositions d w).card = qWeight w
  | [] => rfl
  | .U :: w => by simp [markedPositions, shiftFinset, qWeight, card_markedPositions d w]
  | .D :: w => by simp [markedPositions, shiftFinset, qWeight, card_markedPositions d w]
  | .M :: w => by
    have h0 : 0 ∉ shiftFinset (d + 3) (markedPositions d w) := by simp [shiftFinset]
    rw [markedPositions, Finset.card_insert_of_notMem h0, shiftFinset, Finset.card_map,
      card_markedPositions d w, qWeight, Nat.add_comm]

private lemma markedPositions_subset (d : ℕ) : ∀ w : List ClusterStep,
    markedPositions d w ⊆ dduPositions d (expandWord d w)
  | [] => Finset.empty_subset _
  | .U :: w => fun j hj ↦ by
    simp only [markedPositions, shiftFinset, Finset.mem_map, Function.Embedding.coeFn_mk] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    obtain ⟨hlen, heq⟩ := mem_dduPositions.mp (markedPositions_subset d w hi)
    rw [expandWord_cons, expandStep, List.singleton_append]
    exact mem_dduPositions.mpr ⟨by simp only [List.length_cons]; omega, by simpa using heq⟩
  | .D :: w => fun j hj ↦ by
    simp only [markedPositions, shiftFinset, Finset.mem_map, Function.Embedding.coeFn_mk] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    obtain ⟨hlen, heq⟩ := mem_dduPositions.mp (markedPositions_subset d w hi)
    rw [expandWord_cons, expandStep, List.singleton_append]
    exact mem_dduPositions.mpr ⟨by simp only [List.length_cons]; omega, by simpa using heq⟩
  | .M :: w => fun j hj ↦ by
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · rw [expandWord_cons, expandStep]
      exact mem_dduPositions.mpr ⟨by simp [length_dduFactor], by simp [length_dduFactor]⟩
    · simp only [shiftFinset, Finset.mem_map, Function.Embedding.coeFn_mk] at hj'
      obtain ⟨i, hi, rfl⟩ := hj'
      obtain ⟨hlen, heq⟩ := mem_dduPositions.mp (markedPositions_subset d w hi)
      rw [expandWord_cons, expandStep]
      exact mem_dduPositions.mpr ⟨by simp only [List.length_append, length_dduFactor]; omega, by
        rw [List.drop_append,
          List.drop_of_length_le (by rw [length_dduFactor]; exact Nat.le_add_left _ _),
          List.nil_append, length_dduFactor, Nat.add_sub_cancel]
        exact heq⟩

private lemma zero_mem_markedPositions_iff {d : ℕ} : ∀ {w : List ClusterStep},
    0 ∈ markedPositions d w ↔ ∃ t, w = .M :: t
  | [] => by simp [markedPositions]
  | .M :: t => by simp [markedPositions]
  | .U :: _ => by simp [markedPositions, shiftFinset]
  | .D :: _ => by simp [markedPositions, shiftFinset]

private lemma shiftFinset_inj {k : ℕ} {A B : Finset ℕ}
    (h : shiftFinset k A = shiftFinset k B) : A = B := by
  ext x; simpa [shiftFinset] using Finset.ext_iff.mp h (x + k)

private lemma expandWord_markedPositions_inj (d : ℕ) : ∀ {w₁ w₂ : List ClusterStep},
    expandWord d w₁ = expandWord d w₂ →
      markedPositions d w₁ = markedPositions d w₂ → w₁ = w₂
  | [], [], _, _ => rfl
  | [], s :: _, hexp, _ => by cases s <;> simp [expandWord, expandStep, dduFactor] at hexp
  | s :: _, [], hexp, _ => by cases s <;> simp [expandWord, expandStep, dduFactor] at hexp
  | .M :: t₁, w₂, hexp, hpos => by
    obtain ⟨t₂, rfl⟩ := zero_mem_markedPositions_iff.mp
      (hpos ▸ zero_mem_markedPositions_iff.mpr ⟨t₁, rfl⟩)
    simp only [expandWord, List.flatMap_cons, List.append_cancel_left_eq] at hexp
    have h01 : 0 ∉ shiftFinset (d + 3) (markedPositions d t₁) := by simp [shiftFinset]
    have h02 : 0 ∉ shiftFinset (d + 3) (markedPositions d t₂) := by simp [shiftFinset]
    have herase := congrArg (·.erase 0) hpos
    rw [markedPositions, markedPositions, Finset.erase_insert h01, Finset.erase_insert h02]
      at herase
    rw [expandWord_markedPositions_inj d hexp (shiftFinset_inj herase)]
  | .U :: t₁, s₂ :: t₂, hexp, hpos => by
    have h0 : 0 ∉ markedPositions d (s₂ :: t₂) := fun h ↦ by
      obtain ⟨_, h'⟩ := zero_mem_markedPositions_iff.mp (hpos.symm ▸ h); cases h'
    cases s₂ with
    | M => exact absurd (zero_mem_markedPositions_iff.mpr ⟨t₂, rfl⟩) h0
    | D => simp [expandWord, expandStep] at hexp
    | U =>
      simp only [expandWord, List.flatMap_cons, expandStep, List.cons_append,
        List.cons.injEq, true_and] at hexp
      exact congrArg (ClusterStep.U :: ·)
        (expandWord_markedPositions_inj d hexp (shiftFinset_inj hpos))
  | .D :: t₁, s₂ :: t₂, hexp, hpos => by
    have h0 : 0 ∉ markedPositions d (s₂ :: t₂) := fun h ↦ by
      obtain ⟨_, h'⟩ := zero_mem_markedPositions_iff.mp (hpos.symm ▸ h); cases h'
    cases s₂ with
    | M => exact absurd (zero_mem_markedPositions_iff.mpr ⟨t₂, rfl⟩) h0
    | U => simp [expandWord, expandStep] at hexp
    | D =>
      simp only [expandWord, List.flatMap_cons, expandStep, List.cons_append,
        List.cons.injEq, true_and] at hexp
      exact congrArg (ClusterStep.D :: ·)
        (expandWord_markedPositions_inj d hexp (shiftFinset_inj hpos))

private lemma exists_clusterWord_of_subset (d : ℕ) : ∀ (n : ℕ) (u : List DyckStep) (S : Finset ℕ),
    u.length = n → S ⊆ dduPositions d u → ∃ w, expandWord d w = u ∧ markedPositions d w = S := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u S hlen hS
    rcases u with _ | ⟨s, u'⟩
    · refine ⟨[], rfl, ?_⟩
      ext i; simp only [markedPositions, Finset.notMem_empty, false_iff]
      intro hi; have := mem_dduPositions.mp (hS hi); simp at this
    · by_cases h0 : 0 ∈ S
      · obtain ⟨hdlen, htake⟩ := mem_dduPositions.mp (hS h0)
        set v := (s :: u').drop (d + 3)
        have huv : s :: u' = dduFactor d ++ v := by
          rw [← List.take_append_drop (d + 3) (s :: u'), ← htake]; rfl
        let S' : Finset ℕ := (Finset.range v.length).filter fun k ↦ k + (d + 3) ∈ S
        have hS' : S' ⊆ dduPositions d v := fun k hk ↦ by
          simp only [S', Finset.mem_filter, Finset.mem_range] at hk
          obtain ⟨hklen, hkdrop⟩ := mem_dduPositions.mp (hS hk.2)
          rw [huv] at hklen hkdrop
          refine mem_dduPositions.mpr
            ⟨by simp only [List.length_append, length_dduFactor] at hklen; omega, ?_⟩
          rw [List.drop_append,
            List.drop_of_length_le (by rw [length_dduFactor]; exact Nat.le_add_left _ _),
            List.nil_append, length_dduFactor, Nat.add_sub_cancel] at hkdrop
          exact hkdrop
        obtain ⟨w', hw'exp, hw'S⟩ := ih v.length (by rw [← hlen]; simp [v]) v S' rfl hS'
        refine ⟨.M :: w', by rw [expandWord_cons, expandStep, hw'exp, huv], ?_⟩
        simp only [markedPositions, hw'S]; ext j
        simp only [Finset.mem_insert, shiftFinset, Finset.mem_map, Function.Embedding.coeFn_mk,
          S', Finset.mem_filter, Finset.mem_range]
        refine ⟨by rintro (rfl | ⟨k, ⟨_, hkS⟩, rfl⟩); exacts [h0, hkS], fun hj ↦ ?_⟩
        rcases eq_or_ne j 0 with rfl | hj0
        · exact Or.inl rfl
        · have hdisj : d + 3 ≤ j := by
            have := dduPositions_disjoint (hS h0) (hS hj) (Nat.pos_of_ne_zero hj0); omega
          have hjlen := (mem_dduPositions.mp (hS hj)).1; rw [huv] at hjlen
          refine Or.inr ⟨j - (d + 3), ⟨?_, by rwa [Nat.sub_add_cancel hdisj]⟩,
            Nat.sub_add_cancel hdisj⟩
          simp only [List.length_append, length_dduFactor] at hjlen; omega
      · let S' : Finset ℕ := (Finset.range u'.length).filter fun k ↦ k + 1 ∈ S
        have hS' : S' ⊆ dduPositions d u' := fun k hk ↦ by
          simp only [S', Finset.mem_filter, Finset.mem_range] at hk
          obtain ⟨hklen, hkdrop⟩ := mem_dduPositions.mp (hS hk.2)
          exact mem_dduPositions.mpr ⟨by simp only [List.length_cons] at hklen; omega,
            by simpa using hkdrop⟩
        obtain ⟨w', hw'exp, hw'S⟩ := ih u'.length (by rw [← hlen]; simp) u' S' rfl hS'
        let c : ClusterStep := match s with | .U => .U | .D => .D
        refine ⟨c :: w', by cases s <;> simp [c, expandWord_cons, expandStep, hw'exp], ?_⟩
        have hmp : markedPositions d (c :: w') = shiftFinset 1 S' := by
          cases s <;> simp [c, markedPositions, hw'S]
        rw [hmp]; ext j
        simp only [shiftFinset, Finset.mem_map, Function.Embedding.coeFn_mk, S',
          Finset.mem_filter, Finset.mem_range]
        refine ⟨fun ⟨k, ⟨_, hkS⟩, hkj⟩ ↦ hkj ▸ hkS, fun hj ↦ ?_⟩
        rcases j with _ | k
        · exact absurd hj h0
        · have hjlen := (mem_dduPositions.mp (hS hj)).1
          exact ⟨k, ⟨by simp at hjlen; omega, hj⟩, rfl⟩

/-! ### Grammar decompositions and OGF equations -/

private lemma endHeight_add (d : ℕ) (a b : ℤ) : ∀ w : List ClusterStep,
    endHeight d (a + b) w = a + endHeight d b w
  | [] => rfl
  | s :: w => by rw [endHeight, endHeight, add_assoc, endHeight_add d a (b + stepDelta d s) w]

private lemma endHeight_append (d : ℕ) (h : ℤ) : ∀ w₁ w₂ : List ClusterStep,
    endHeight d h (w₁ ++ w₂) = endHeight d (endHeight d h w₁) w₂
  | [], _ => rfl
  | s :: w₁, w₂ => endHeight_append d (h + stepDelta d s) w₁ w₂

private lemma allNonneg_append (d : ℕ) : ∀ (w₁ w₂ : List ClusterStep) (h : ℤ),
    AllNonneg d h (w₁ ++ w₂) = (AllNonneg d h w₁ && AllNonneg d (endHeight d h w₁) w₂)
  | [], w₂, h => by by_cases hh : 0 ≤ h <;> cases w₂ <;> simp [AllNonneg, endHeight, hh]
  | s :: w₁, w₂, h => by
    simp [AllNonneg, endHeight, allNonneg_append d w₁ w₂ (h + stepDelta d s), Bool.and_assoc]

private lemma markedGeTwo_append (d : ℕ) : ∀ (w₁ w₂ : List ClusterStep) (h : ℤ),
    MarkedGeTwo d h (w₁ ++ w₂) = (MarkedGeTwo d h w₁ && MarkedGeTwo d (endHeight d h w₁) w₂)
  | [], _, _ => by simp [MarkedGeTwo, endHeight]
  | s :: w₁, w₂, h => by
    cases s <;> simp [MarkedGeTwo, endHeight, markedGeTwo_append d w₁ w₂, Bool.and_assoc]

private lemma xWeight_append (d : ℕ) : ∀ w₁ w₂ : List ClusterStep,
    xWeight d (w₁ ++ w₂) = xWeight d w₁ + xWeight d w₂
  | [], _ => by simp [xWeight]
  | s :: w₁, w₂ => by simp [xWeight, xWeight_append d w₁ w₂, Nat.add_assoc]

private lemma qWeight_append : ∀ w₁ w₂ : List ClusterStep,
    qWeight (w₁ ++ w₂) = qWeight w₁ + qWeight w₂
  | [], _ => by simp [qWeight]
  | s :: w₁, w₂ => by cases s <;> simp [qWeight, qWeight_append w₁ w₂, Nat.add_assoc]

private lemma nonneg_of_allNonneg {d : ℕ} {z : ℤ} {w : List ClusterStep}
    (h : AllNonneg d z w = true) : 0 ≤ z := by
  cases w <;> simp only [AllNonneg, Bool.and_eq_true, decide_eq_true_eq] at h <;> omega

private lemma allNonneg_add_nat (d k : ℕ) : ∀ (w : List ClusterStep) (c : ℤ),
    AllNonneg d c w = true → AllNonneg d (k + c) w = true
  | [], c, h => by simp only [AllNonneg, decide_eq_true_eq] at h ⊢; omega
  | s :: w, c, h => by
    simp only [AllNonneg, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨by omega, by simpa [add_assoc] using allNonneg_add_nat d k w (c + stepDelta d s) h.2⟩

private lemma markedGeTwo_two_add (d : ℕ) : ∀ (w : List ClusterStep) (c : ℤ),
    AllNonneg d c w = true → MarkedGeTwo d (2 + c) w = true
  | [], _, _ => rfl
  | .U :: w, c, h => by
    simp only [AllNonneg, Bool.and_eq_true] at h
    simpa [MarkedGeTwo, add_assoc] using markedGeTwo_two_add d w (c + stepDelta d .U) h.2
  | .D :: w, c, h => by
    simp only [AllNonneg, Bool.and_eq_true] at h
    simpa [MarkedGeTwo, add_assoc] using markedGeTwo_two_add d w (c + stepDelta d .D) h.2
  | .M :: w, c, h => by
    simp only [AllNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [MarkedGeTwo, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by simpa [add_assoc] using markedGeTwo_two_add d w (c + stepDelta d .M) h.2⟩

private lemma markedGeTwo_zero_one_add : ∀ (w : List ClusterStep) (c : ℤ),
    AllNonneg 0 c w = true → MarkedGeTwo 0 (1 + c) w = true
  | [], _, _ => rfl
  | .U :: w, c, h => by
    simp only [AllNonneg, Bool.and_eq_true] at h
    simpa [MarkedGeTwo, add_assoc] using markedGeTwo_zero_one_add w (c + stepDelta 0 .U) h.2
  | .D :: w, c, h => by
    simp only [AllNonneg, Bool.and_eq_true] at h
    simpa [MarkedGeTwo, add_assoc] using markedGeTwo_zero_one_add w (c + stepDelta 0 .D) h.2
  | .M :: w, c, h => by
    simp only [AllNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc := nonneg_of_allNonneg h.2
    simp only [stepDelta, Nat.cast_zero, zero_sub] at hc
    simp only [MarkedGeTwo, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by simpa [add_assoc] using markedGeTwo_zero_one_add w (c + stepDelta 0 .M) h.2⟩

private lemma length_add_endHeight_le (d : ℕ) : ∀ (w : List ClusterStep) (h : ℤ),
    (w.length : ℤ) + (endHeight d h w - h) ≤ 2 * (xWeight d w : ℤ)
  | [], h => by simp [endHeight, xWeight]
  | s :: w, h => by
    have ih := length_add_endHeight_le d w (h + stepDelta d s)
    cases s <;> simp only [List.length_cons, endHeight, xWeight, stepXWeight, stepDelta] at ih ⊢ <;>
      push_cast at ih ⊢ <;> linarith

private def wordsOfLen : ℕ → Finset (List ClusterStep)
  | 0 => {[]}
  | L + 1 => (wordsOfLen L).biUnion fun w ↦ {.U :: w, .D :: w, .M :: w}

private lemma mem_wordsOfLen : ∀ {L : ℕ} {w : List ClusterStep},
    w ∈ wordsOfLen L ↔ w.length = L
  | 0, w => by simp [wordsOfLen]
  | L + 1, w => by
    simp only [wordsOfLen, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
      mem_wordsOfLen]
    refine ⟨by rintro ⟨u, rfl, rfl | rfl | rfl⟩ <;> rfl, fun h ↦ ?_⟩
    rcases w with _ | ⟨s, u⟩; · simp at h
    exact ⟨u, by simpa using h, by cases s <;> simp⟩

private def wordsLe (L : ℕ) : Finset (List ClusterStep) :=
  (Finset.range (L + 1)).biUnion wordsOfLen

private def tailFinset (d k n : ℕ) : Finset (List ClusterStep) :=
  (wordsLe (k + 2 * n)).filter fun w ↦
    AllNonneg d k w && decide (endHeight d k w = 0) && decide (xWeight d w = n)

private lemma mem_tailFinset {d k n : ℕ} {w : List ClusterStep} :
    w ∈ tailFinset d k n ↔
      AllNonneg d k w = true ∧ endHeight d k w = 0 ∧ xWeight d w = n := by
  simp only [tailFinset, wordsLe, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    mem_wordsOfLen, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine ⟨fun h ↦ h.2, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨w.length, ?_, rfl⟩, h1, h2, h3⟩⟩
  have hb := length_add_endHeight_le d w k; rw [h2, h3] at hb; omega

private def pFinset (d n : ℕ) : Finset (List ClusterStep) := tailFinset d 0 n
private def qFinset (d n : ℕ) : Finset (List ClusterStep) :=
  (pFinset d n).filter fun w ↦ MarkedGeTwo d 0 w
private def elevFinset (d n : ℕ) : Finset (List ClusterStep) :=
  (pFinset d n).filter fun w ↦ MarkedGeTwo d 1 w

private lemma pFinset_zero (d : ℕ) : pFinset d 0 = {[]} := by
  ext w; simp only [pFinset, mem_tailFinset, Nat.cast_zero, Finset.mem_singleton]
  refine ⟨fun ⟨hnn, _, hx⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩
  rcases w with _ | ⟨s, u⟩; · rfl
  cases s with
  | U => simp [xWeight, stepXWeight] at hx
  | M => simp [xWeight, stepXWeight] at hx
  | D =>
    rw [AllNonneg, Bool.and_eq_true] at hnn
    exact absurd (nonneg_of_allNonneg hnn.2) (by simp [stepDelta])

private noncomputable def ogfOf (A : ℕ → Finset (List ClusterStep)) :
    PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n ↦ ∑ w ∈ A n, (Polynomial.X : Polynomial ℚ) ^ qWeight w

private def splitFirstHit (d : ℕ) :
    ℕ → List ClusterStep → Option (List ClusterStep × ClusterStep × List ClusterStep)
  | 0, .D :: rest => some ([], .D, rest)
  | m + 1, .D :: rest => (splitFirstHit d m rest).map fun (w₁, s, w₂) ↦ (.D :: w₁, s, w₂)
  | m, .U :: rest => (splitFirstHit d (m + 1) rest).map fun (w₁, s, w₂) ↦ (.U :: w₁, s, w₂)
  | m, .M :: rest => match d, m with
    | 0, 0 => some ([], .M, rest)
    | 0, m' + 1 => (splitFirstHit 0 m' rest).map fun (w₁, s, w₂) ↦ (.M :: w₁, s, w₂)
    | d' + 1, m => (splitFirstHit (d' + 1) (m + d') rest).map fun (w₁, s, w₂) ↦ (.M :: w₁, s, w₂)
  | _, [] => none

private lemma splitFirstHit_complete (d k : ℕ) :
    ∀ (w : List ClusterStep) (m : ℕ),
      AllNonneg d (k + 1 + m) w = true → endHeight d (k + 1 + m) w = 0 →
        ∃ w₁ s w₂, splitFirstHit d m w = some (w₁, s, w₂) ∧ (s = .D ∨ (d = 0 ∧ s = .M)) ∧
          w = w₁ ++ s :: w₂ ∧ AllNonneg d m w₁ = true ∧ endHeight d m w₁ = 0 ∧
          AllNonneg d k w₂ = true ∧ endHeight d k w₂ = 0
  | [], m, _, hend => by simp [endHeight] at hend; omega
  | .D :: rest, 0, hnn, hend => by
    rw [AllNonneg, Bool.and_eq_true] at hnn; rw [endHeight] at hend
    rw [stepDelta, show (k : ℤ) + 1 + (0 : ℕ) + -1 = (k : ℤ) by omega] at hnn hend
    exact ⟨[], .D, rest, rfl, Or.inl rfl, rfl, rfl, rfl, hnn.2, hend⟩
  | .D :: rest, m + 1, hnn, hend => by
    rw [AllNonneg, Bool.and_eq_true] at hnn; rw [endHeight] at hend
    rw [stepDelta, show (k : ℤ) + 1 + ((m + 1 : ℕ) : ℤ) + -1 = (k : ℤ) + 1 + (m : ℤ) by omega]
      at hnn hend
    obtain ⟨w₁, s, w₂, hsp, hs, rfl, hw₁a, hw₁e, hw₂a, hw₂e⟩ :=
      splitFirstHit_complete d k rest m hnn.2 hend
    refine ⟨.D :: w₁, s, w₂, by rw [splitFirstHit, hsp]; rfl, hs, rfl, ?_, ?_, hw₂a, hw₂e⟩
    · rw [AllNonneg, stepDelta, show ((m + 1 : ℕ) : ℤ) + -1 = (m : ℤ) by omega]
      exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (by omega), hw₁a⟩
    · rw [endHeight, stepDelta, show ((m + 1 : ℕ) : ℤ) + -1 = (m : ℤ) by omega]; exact hw₁e
  | .U :: rest, m, hnn, hend => by
    rw [AllNonneg, Bool.and_eq_true] at hnn; rw [endHeight] at hend
    rw [stepDelta, show (k : ℤ) + 1 + (m : ℤ) + 1 = (k : ℤ) + 1 + ((m + 1 : ℕ) : ℤ) by omega]
      at hnn hend
    obtain ⟨w₁, s, w₂, hsp, hs, rfl, hw₁a, hw₁e, hw₂a, hw₂e⟩ :=
      splitFirstHit_complete d k rest (m + 1) hnn.2 hend
    refine ⟨.U :: w₁, s, w₂, by rw [splitFirstHit, hsp]; rfl, hs, rfl, ?_, ?_, hw₂a, hw₂e⟩
    · rw [AllNonneg, stepDelta, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega]
      exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (by omega), hw₁a⟩
    · rw [endHeight, stepDelta, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega]; exact hw₁e
  | .M :: rest, m, hnn, hend => by
    rcases d with _ | d'
    · rcases m with _ | m'
      · rw [AllNonneg, Bool.and_eq_true] at hnn; rw [endHeight] at hend
        rw [stepDelta, show (k : ℤ) + 1 + (0 : ℕ) + ((0 : ℕ) - 1) = (k : ℤ) by omega] at hnn hend
        exact ⟨[], .M, rest, rfl, Or.inr ⟨rfl, rfl⟩, rfl, rfl, rfl, hnn.2, hend⟩
      · rw [AllNonneg, Bool.and_eq_true] at hnn; rw [endHeight] at hend
        rw [stepDelta, show (k : ℤ) + 1 + ((m' + 1 : ℕ) : ℤ) + ((0 : ℕ) - 1) =
          (k : ℤ) + 1 + (m' : ℤ) by omega] at hnn hend
        obtain ⟨w₁, s, w₂, hsp, hs, rfl, hw₁a, hw₁e, hw₂a, hw₂e⟩ :=
          splitFirstHit_complete 0 k rest m' hnn.2 hend
        refine ⟨.M :: w₁, s, w₂, by rw [splitFirstHit, hsp]; rfl, hs, rfl, ?_, ?_, hw₂a, hw₂e⟩
        · rw [AllNonneg, stepDelta,
            show ((m' + 1 : ℕ) : ℤ) + ((0 : ℕ) - 1) = (m' : ℤ) by omega]
          exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (by omega), hw₁a⟩
        · rw [endHeight, stepDelta,
            show ((m' + 1 : ℕ) : ℤ) + ((0 : ℕ) - 1) = (m' : ℤ) by omega]; exact hw₁e
    · rw [AllNonneg, Bool.and_eq_true] at hnn; rw [endHeight] at hend
      rw [stepDelta, show (k : ℤ) + 1 + (m : ℤ) + (((d' + 1 : ℕ) : ℤ) - 1) =
        (k : ℤ) + 1 + ((m + d' : ℕ) : ℤ) by omega] at hnn hend
      obtain ⟨w₁, s, w₂, hsp, hs, rfl, hw₁a, hw₁e, hw₂a, hw₂e⟩ :=
        splitFirstHit_complete (d' + 1) k rest (m + d') hnn.2 hend
      refine ⟨.M :: w₁, s, w₂, by rw [splitFirstHit, hsp]; rfl, hs, rfl, ?_, ?_, hw₂a, hw₂e⟩
      · rw [AllNonneg, stepDelta,
          show (m : ℤ) + (((d' + 1 : ℕ) : ℤ) - 1) = ((m + d' : ℕ) : ℤ) by omega]
        exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (by omega), hw₁a⟩
      · rw [endHeight, stepDelta,
          show (m : ℤ) + (((d' + 1 : ℕ) : ℤ) - 1) = ((m + d' : ℕ) : ℤ) by omega]; exact hw₁e

private lemma splitFirstHit_append {d : ℕ} {s : ClusterStep}
    (hs : s = .D ∨ (d = 0 ∧ s = .M)) (w₂ : List ClusterStep) :
    ∀ (w₁ : List ClusterStep) (m : ℕ), AllNonneg d m w₁ = true → endHeight d m w₁ = 0 →
      splitFirstHit d m (w₁ ++ s :: w₂) = some (w₁, s, w₂)
  | [], m, _, hend => by
    simp only [endHeight, Nat.cast_eq_zero] at hend; subst hend
    rcases hs with rfl | ⟨rfl, rfl⟩ <;> rfl
  | .U :: u, m, hnn, hend => by
    rw [AllNonneg, Bool.and_eq_true] at hnn; rw [endHeight] at hend
    rw [stepDelta, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega] at hnn hend
    rw [List.cons_append, splitFirstHit, splitFirstHit_append hs w₂ u (m + 1) hnn.2 hend]; rfl
  | .D :: u, m, hnn, hend => by
    rcases m with _ | m'
    · rw [AllNonneg, Bool.and_eq_true] at hnn
      exact absurd (nonneg_of_allNonneg hnn.2) (by simp [stepDelta])
    · rw [AllNonneg, Bool.and_eq_true] at hnn; rw [endHeight] at hend
      rw [stepDelta, show ((m' + 1 : ℕ) : ℤ) + -1 = (m' : ℤ) by omega] at hnn hend
      rw [List.cons_append, splitFirstHit, splitFirstHit_append hs w₂ u m' hnn.2 hend]; rfl
  | .M :: u, m, hnn, hend => by
    rcases d with _ | d'
    · rcases m with _ | m'
      · rw [AllNonneg, Bool.and_eq_true] at hnn
        exact absurd (nonneg_of_allNonneg hnn.2) (by simp [stepDelta])
      · rw [AllNonneg, Bool.and_eq_true] at hnn; rw [endHeight] at hend
        rw [stepDelta, show ((m' + 1 : ℕ) : ℤ) + ((0 : ℕ) - 1) = (m' : ℤ) by omega] at hnn hend
        rw [List.cons_append, splitFirstHit, splitFirstHit_append hs w₂ u m' hnn.2 hend]; rfl
    · rw [AllNonneg, Bool.and_eq_true] at hnn; rw [endHeight] at hend
      rw [stepDelta, show (m : ℤ) + (((d' + 1 : ℕ) : ℤ) - 1) = ((m + d' : ℕ) : ℤ) by omega]
        at hnn hend
      rw [List.cons_append, splitFirstHit, splitFirstHit_append hs w₂ u (m + d') hnn.2 hend]; rfl

private lemma sum_mul_antidiag (A B : ℕ → Finset (List ClusterStep)) (n : ℕ) :
    PowerSeries.coeff n (ogfOf A * ogfOf B) =
      ∑ x ∈ (Finset.antidiagonal n).sigma (fun p ↦ A p.1 ×ˢ B p.2),
        (Polynomial.X : Polynomial ℚ) ^ (qWeight x.2.1 + qWeight x.2.2) := by
  rw [PowerSeries.coeff_mul, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [ogfOf, PowerSeries.coeff_mk, Finset.sum_mul_sum, ← pow_add]
  exact (Finset.sum_product (A p.1) (B p.2)
    (fun x ↦ (Polynomial.X : Polynomial ℚ) ^ (qWeight x.1 + qWeight x.2))).symm

private lemma tail_step_props {d k : ℕ} {w₁ w₂ : List ClusterStep} {s : ClusterStep}
    (hw₁ : w₁ ∈ pFinset d (xWeight d w₁)) (hw₂ : w₂ ∈ tailFinset d k (xWeight d w₂))
    (hs : s = .D ∨ (d = 0 ∧ s = .M)) :
    AllNonneg d (k + 1) (w₁ ++ s :: w₂) = true ∧ endHeight d (k + 1) (w₁ ++ s :: w₂) = 0 := by
  obtain ⟨h1a, h1e, -⟩ := mem_tailFinset.mp hw₁
  obtain ⟨h2a, h2e, -⟩ := mem_tailFinset.mp hw₂
  have h1k : AllNonneg d ((k + 1 : ℕ) + (0 : ℕ)) w₁ = true := allNonneg_add_nat d (k + 1) w₁ 0 h1a
  have h1e' : endHeight d 0 w₁ = 0 := by simpa using h1e
  have he1 : endHeight d (k + 1) w₁ = k + 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (endHeight_add d (k + 1) 0 w₁).trans (by rw [h1e']; ring)
  rw [allNonneg_append, endHeight_append, he1]
  rcases hs with rfl | ⟨rfl, rfl⟩
  · refine ⟨(Bool.and_eq_true _ _).mpr ⟨by simpa using h1k, ?_⟩, ?_⟩
    · rw [AllNonneg.eq_def]
      dsimp only
      rw [stepDelta, show (k : ℤ) + 1 + -1 = k by ring]
      exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (by omega), h2a⟩
    · rw [endHeight, stepDelta, show (k : ℤ) + 1 + -1 = k by ring]; exact h2e
  · refine ⟨(Bool.and_eq_true _ _).mpr ⟨by simpa using h1k, ?_⟩, ?_⟩
    · rw [AllNonneg.eq_def]
      dsimp only
      rw [stepDelta, show (k : ℤ) + 1 + ((0 : ℕ) - 1) = k by ring]
      exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (by omega), h2a⟩
    · rw [endHeight, stepDelta, show (k : ℤ) + 1 + ((0 : ℕ) - 1) = k by ring]; exact h2e

private lemma ogf_pZero_eq : ogfOf (pFinset 0) = PSeries 0 := by
  have hp : ogfOf (pFinset 0) = 1 + PowerSeries.X * ogfOf (tailFinset 0 1) := by
    refine PowerSeries.ext fun n ↦ ?_
    rcases n with _ | n
    · simp [ogfOf, pFinset_zero, qWeight]
    · simp only [map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false, zero_add,
        PowerSeries.coeff_succ_X_mul, ogfOf, PowerSeries.coeff_mk]
      symm
      refine Finset.sum_bij (fun u _ ↦ .U :: u) (fun u hu ↦ ?_)
        (fun _ _ _ _ h ↦ List.cons.inj h |>.2) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
      · obtain ⟨ha, he, hx⟩ := mem_tailFinset.mp hu
        exact mem_tailFinset.mpr ⟨by simpa [AllNonneg, stepDelta] using ha,
          by simpa [endHeight, stepDelta] using he,
          by simp [xWeight, stepXWeight, hx, Nat.add_comm]⟩
      · obtain ⟨ha, he, hx⟩ := mem_tailFinset.mp hw
        rcases w with _ | ⟨s, u⟩; · simp [xWeight] at hx
        cases s with
        | D =>
          rw [AllNonneg, Bool.and_eq_true] at ha
          exact absurd (nonneg_of_allNonneg ha.2) (by simp [stepDelta])
        | M =>
          rw [AllNonneg, Bool.and_eq_true] at ha
          exact absurd (nonneg_of_allNonneg ha.2) (by simp [stepDelta])
        | U =>
          refine ⟨u, mem_tailFinset.mpr ⟨by simpa [AllNonneg, stepDelta] using ha,
            by simpa [endHeight, stepDelta] using he, ?_⟩, rfl⟩
          simp [xWeight, stepXWeight] at hx; omega
  have ht : ogfOf (tailFinset 0 1) = ogfOf (pFinset 0) ^ 2 +
      PowerSeries.C Polynomial.X * PowerSeries.X * ogfOf (pFinset 0) ^ 2 := by
    let isD : List ClusterStep → Bool := fun w ↦
      match splitFirstHit 0 0 w with | some (_, .D, _) => true | _ => false
    refine PowerSeries.ext fun n ↦ ?_
    rw [map_add, ogfOf, PowerSeries.coeff_mk,
      ← Finset.sum_filter_add_sum_filter_not (tailFinset 0 1 n) (fun w ↦ isD w = true)]
    congr 1
    · rw [pow_two, sum_mul_antidiag]; symm
      refine Finset.sum_bij (fun x _ ↦ x.2.1 ++ .D :: x.2.2) (fun ⟨⟨a, b⟩, w₁, w₂⟩ hx ↦ ?_)
        (fun ⟨⟨a₁, b₁⟩, u₁, v₁⟩ h1 ⟨⟨a₂, b₂⟩, u₂, v₂⟩ h2 heq ↦ ?_) (fun w hw ↦ ?_)
        (fun x _ ↦ by simp [qWeight_append, qWeight])
      · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product] at hx
        have h1x := (mem_tailFinset.mp hx.2.1).2.2; have h2x := (mem_tailFinset.mp hx.2.2).2.2
        obtain ⟨ha, he⟩ := tail_step_props (k := 0) (h1x.symm ▸ hx.2.1) (h2x.symm ▸ hx.2.2)
          (Or.inl rfl)
        refine Finset.mem_filter.mpr ⟨mem_tailFinset.mpr ⟨by simpa using ha, by simpa using he,
          by simp [xWeight_append, xWeight, stepXWeight, h1x, h2x, hx.1]⟩, ?_⟩
        have hsp := splitFirstHit_append (d := 0) (Or.inl rfl) w₂ w₁ 0
          (mem_tailFinset.mp hx.2.1).1 (mem_tailFinset.mp hx.2.1).2.1
        simp [isD, hsp]
      · simp only [Finset.mem_sigma, Finset.mem_product, pFinset, mem_tailFinset] at h1 h2
        have hsp1 := splitFirstHit_append (d := 0) (Or.inl rfl) v₁ u₁ 0 h1.2.1.1 h1.2.1.2.1
        have hsp2 := splitFirstHit_append (d := 0) (Or.inl rfl) v₂ u₂ 0 h2.2.1.1 h2.2.1.2.1
        rw [heq, hsp2, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hsp1
        rcases hsp1 with ⟨rfl, -, rfl⟩; ext <;> simp_all
      · obtain ⟨htw, hd⟩ := Finset.mem_filter.mp hw
        obtain ⟨ha, he, hx⟩ := mem_tailFinset.mp htw
        obtain ⟨w₁, s, w₂, hsp, hs, rfl, hw₁a, hw₁e, hw₂a, hw₂e⟩ :=
          splitFirstHit_complete 0 0 w 0 (by simpa using ha) (by simpa using he)
        rcases hs with rfl | ⟨-, rfl⟩
        · refine ⟨⟨(xWeight 0 w₁, xWeight 0 w₂), w₁, w₂⟩, ?_, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product, pFinset,
            mem_tailFinset]
          simp only [xWeight_append, xWeight, stepXWeight, zero_add] at hx
          exact ⟨hx, ⟨hw₁a, hw₁e, trivial⟩, ⟨hw₂a, hw₂e, trivial⟩⟩
        · simp [isD, hsp] at hd
    · rw [mul_assoc, PowerSeries.coeff_C_mul]
      rcases n with _ | m
      · simp only [PowerSeries.coeff_zero_X_mul, mul_zero]
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        obtain ⟨htw, hd⟩ := Finset.mem_filter.mp hw
        obtain ⟨ha, he, hx⟩ := mem_tailFinset.mp htw
        obtain ⟨w₁, s, w₂, hsp, hs, rfl, _, _, _, _⟩ :=
          splitFirstHit_complete 0 0 w 0 (by simpa using ha) (by simpa using he)
        rcases hs with rfl | ⟨-, rfl⟩
        · exact absurd (by simp [isD, hsp]) hd
        · simp [xWeight_append, xWeight, stepXWeight] at hx
      · rw [PowerSeries.coeff_succ_X_mul, pow_two, sum_mul_antidiag, Finset.mul_sum]; symm
        refine Finset.sum_bij (fun x _ ↦ x.2.1 ++ .M :: x.2.2) (fun ⟨⟨a, b⟩, w₁, w₂⟩ hx ↦ ?_)
          (fun ⟨⟨a₁, b₁⟩, u₁, v₁⟩ h1 ⟨⟨a₂, b₂⟩, u₂, v₂⟩ h2 heq ↦ ?_) (fun w hw ↦ ?_)
          (fun x _ ↦ by simp [qWeight_append, qWeight, pow_add]; ring)
        · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product] at hx
          have h1x := (mem_tailFinset.mp hx.2.1).2.2; have h2x := (mem_tailFinset.mp hx.2.2).2.2
          obtain ⟨ha, he⟩ := tail_step_props (k := 0) (h1x.symm ▸ hx.2.1) (h2x.symm ▸ hx.2.2)
            (Or.inr ⟨rfl, rfl⟩)
          refine Finset.mem_filter.mpr ⟨mem_tailFinset.mpr ⟨by simpa using ha, by simpa using he,
            by simp [xWeight_append, xWeight, stepXWeight, h1x, h2x]; omega⟩, ?_⟩
          have hsp := splitFirstHit_append (d := 0) (Or.inr ⟨rfl, rfl⟩) w₂ w₁ 0
            (mem_tailFinset.mp hx.2.1).1 (mem_tailFinset.mp hx.2.1).2.1
          simp [isD, hsp]
        · simp only [Finset.mem_sigma, Finset.mem_product, pFinset, mem_tailFinset] at h1 h2
          have hsp1 := splitFirstHit_append (d := 0) (Or.inr ⟨rfl, rfl⟩) v₁ u₁ 0
            h1.2.1.1 h1.2.1.2.1
          have hsp2 := splitFirstHit_append (d := 0) (Or.inr ⟨rfl, rfl⟩) v₂ u₂ 0
            h2.2.1.1 h2.2.1.2.1
          rw [heq, hsp2, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hsp1
          rcases hsp1 with ⟨rfl, -, rfl⟩; ext <;> simp_all
        · obtain ⟨htw, hd⟩ := Finset.mem_filter.mp hw
          obtain ⟨ha, he, hx⟩ := mem_tailFinset.mp htw
          obtain ⟨w₁, s, w₂, hsp, hs, rfl, hw₁a, hw₁e, hw₂a, hw₂e⟩ :=
            splitFirstHit_complete 0 0 w 0 (by simpa using ha) (by simpa using he)
          rcases hs with rfl | ⟨-, rfl⟩
          · exact absurd (by simp [isD, hsp]) hd
          · refine ⟨⟨(xWeight 0 w₁, xWeight 0 w₂), w₁, w₂⟩, ?_, rfl⟩
            simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product, pFinset,
              mem_tailFinset]
            simp only [xWeight_append, xWeight, stepXWeight] at hx
            exact ⟨by omega, ⟨hw₁a, hw₁e, trivial⟩, ⟨hw₂a, hw₂e, trivial⟩⟩
  refine PSeries_zero_unique ?_
  calc ogfOf (pFinset 0)
      = 1 + PowerSeries.X * (ogfOf (pFinset 0) ^ 2 +
          PowerSeries.C Polynomial.X * PowerSeries.X * ogfOf (pFinset 0) ^ 2) := by
        conv_lhs => rw [hp, ht]
    _ = 1 + PowerSeries.X * ogfOf (pFinset 0) ^ 2 +
          PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 * ogfOf (pFinset 0) ^ 2 := by ring

private lemma ogf_tail_succ {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ogfOf (tailFinset d (k + 1)) = ogfOf (pFinset d) * ogfOf (tailFinset d k) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [sum_mul_antidiag, ogfOf, PowerSeries.coeff_mk]; symm
  refine Finset.sum_bij (fun x _ ↦ x.2.1 ++ .D :: x.2.2) (fun ⟨⟨a, b⟩, w₁, w₂⟩ hx ↦ ?_)
    (fun ⟨⟨a₁, b₁⟩, u₁, v₁⟩ h1 ⟨⟨a₂, b₂⟩, u₂, v₂⟩ h2 heq ↦ ?_) (fun w hw ↦ ?_)
    (fun x _ ↦ by simp [qWeight_append, qWeight])
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product] at hx
    have h1x := (mem_tailFinset.mp hx.2.1).2.2; have h2x := (mem_tailFinset.mp hx.2.2).2.2
    obtain ⟨ha, he⟩ := tail_step_props (h1x.symm ▸ hx.2.1) (h2x.symm ▸ hx.2.2) (Or.inl rfl)
    exact mem_tailFinset.mpr ⟨by simpa [Nat.cast_add, Nat.cast_one] using ha,
      by simpa [Nat.cast_add, Nat.cast_one] using he,
      by simp [xWeight_append, xWeight, stepXWeight, h1x, h2x, hx.1]⟩
  · simp only [Finset.mem_sigma, Finset.mem_product, pFinset, mem_tailFinset] at h1 h2
    have hsp1 := splitFirstHit_append (d := d) (Or.inl rfl) v₁ u₁ 0 h1.2.1.1 h1.2.1.2.1
    have hsp2 := splitFirstHit_append (d := d) (Or.inl rfl) v₂ u₂ 0 h2.2.1.1 h2.2.1.2.1
    rw [heq, hsp2, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hsp1
    rcases hsp1 with ⟨rfl, -, rfl⟩; ext <;> simp_all
  · obtain ⟨ha, he, hx⟩ := mem_tailFinset.mp hw
    obtain ⟨w₁, s, w₂, _, hs, rfl, hw₁a, hw₁e, hw₂a, hw₂e⟩ :=
      splitFirstHit_complete d k w 0 (by simpa [Nat.cast_add, Nat.cast_one] using ha)
        (by simpa [Nat.cast_add, Nat.cast_one] using he)
    rcases hs with rfl | ⟨hd0, -⟩; swap; · omega
    refine ⟨⟨(xWeight d w₁, xWeight d w₂), w₁, w₂⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product, pFinset,
      mem_tailFinset]
    simp only [xWeight_append, xWeight, stepXWeight, zero_add] at hx
    exact ⟨hx, ⟨hw₁a, hw₁e, trivial⟩, ⟨hw₂a, hw₂e, trivial⟩⟩

private lemma ogf_tail_eq {d : ℕ} (hd : 1 ≤ d) : ∀ k : ℕ,
    ogfOf (tailFinset d k) = ogfOf (pFinset d) ^ (k + 1)
  | 0 => (pow_one _).symm
  | k + 1 => by rw [ogf_tail_succ hd k, ogf_tail_eq hd k, ← pow_succ']

private lemma ogf_pPos_eq {d : ℕ} (hd : 1 ≤ d) : ogfOf (pFinset d) = PSeries d := by
  refine PSeries_pos_unique hd ?_
  rw [← ogf_tail_eq hd 1, show ogfOf (pFinset d) ^ d = ogfOf (tailFinset d (d - 1)) by
    rw [ogf_tail_eq hd (d - 1), Nat.sub_add_cancel hd]]
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | m
  · have h0 : PowerSeries.coeff 0 (PowerSeries.C Polynomial.X * PowerSeries.X ^ (d + 1) *
        ogfOf (tailFinset d (d - 1))) = 0 := by
      rw [show PowerSeries.C Polynomial.X * PowerSeries.X ^ (d + 1) *
          ogfOf (tailFinset d (d - 1)) = PowerSeries.X ^ (d + 1) *
          (PowerSeries.C Polynomial.X * ogfOf (tailFinset d (d - 1))) by ring,
        PowerSeries.coeff_X_pow_mul']
      split_ifs with h; · omega
      · rfl
    rw [map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_zero_X_mul, h0, add_zero,
      add_zero, ogfOf, PowerSeries.coeff_mk, pFinset_zero]
    simp [qWeight]
  · simp only [map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false, zero_add,
      PowerSeries.coeff_succ_X_mul]
    rw [show PowerSeries.C Polynomial.X * PowerSeries.X ^ (d + 1) *
        ogfOf (tailFinset d (d - 1)) = PowerSeries.X ^ (d + 1) *
        (PowerSeries.C Polynomial.X * ogfOf (tailFinset d (d - 1))) by ring,
      PowerSeries.coeff_X_pow_mul']
    let isU : List ClusterStep → Bool := fun w ↦ match w with | .U :: _ => true | _ => false
    rw [ogfOf, PowerSeries.coeff_mk,
      ← Finset.sum_filter_add_sum_filter_not (pFinset d (m + 1)) (fun w ↦ isU w = true)]
    congr 1
    · rw [ogfOf, PowerSeries.coeff_mk]; symm
      refine Finset.sum_bij (fun u _ ↦ .U :: u) (fun u hu ↦ ?_)
        (fun _ _ _ _ h ↦ List.cons.inj h |>.2) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
      · obtain ⟨ha, he, hx⟩ := mem_tailFinset.mp hu
        exact Finset.mem_filter.mpr ⟨mem_tailFinset.mpr
          ⟨by simpa [AllNonneg, stepDelta] using ha, by simpa [endHeight, stepDelta] using he,
            by simp [xWeight, stepXWeight, hx, Nat.add_comm]⟩, rfl⟩
      · obtain ⟨hpw, hu⟩ := Finset.mem_filter.mp hw
        rcases w with _ | ⟨s, u⟩; · simp [isU] at hu
        cases s with
        | D => simp [isU] at hu
        | M => simp [isU] at hu
        | U =>
          obtain ⟨ha, he, hx⟩ := mem_tailFinset.mp hpw
          refine ⟨u, mem_tailFinset.mpr ⟨by simpa [AllNonneg, stepDelta] using ha,
            by simpa [endHeight, stepDelta] using he, ?_⟩, rfl⟩
          simp [xWeight, stepXWeight] at hx; omega
    · split_ifs with hdm
      · rw [PowerSeries.coeff_C_mul, ogfOf, PowerSeries.coeff_mk, Finset.mul_sum]; symm
        refine Finset.sum_bij (fun u _ ↦ .M :: u) (fun u hu ↦ ?_)
          (fun _ _ _ _ h ↦ List.cons.inj h |>.2) (fun w hw ↦ ?_)
          (fun u _ ↦ by simp [qWeight, pow_add])
        · obtain ⟨ha, he, hx⟩ := mem_tailFinset.mp hu
          have hd' : ((0 : ℕ) : ℤ) + stepDelta d .M = ((d - 1 : ℕ) : ℤ) := by
            simp [stepDelta]; omega
          refine Finset.mem_filter.mpr ⟨mem_tailFinset.mpr ⟨?_, ?_, ?_⟩, by simp [isU]⟩
          · rw [AllNonneg.eq_def]; dsimp only; rw [hd']
            exact (Bool.and_eq_true _ _).mpr ⟨rfl, ha⟩
          · rw [endHeight, hd']; exact he
          · simp [xWeight, stepXWeight, hx]; omega
        · obtain ⟨hpw, hnu⟩ := Finset.mem_filter.mp hw
          obtain ⟨ha, he, hx⟩ := mem_tailFinset.mp hpw
          rcases w with _ | ⟨s, u⟩; · simp [xWeight] at hx
          cases s with
          | U => exact absurd rfl hnu
          | D =>
            rw [AllNonneg, Bool.and_eq_true] at ha
            exact absurd (nonneg_of_allNonneg ha.2) (by simp [stepDelta])
          | M =>
            have hd' : ((0 : ℕ) : ℤ) + stepDelta d .M = ((d - 1 : ℕ) : ℤ) := by
              simp [stepDelta]; omega
            rw [AllNonneg, Bool.and_eq_true, hd'] at ha
            rw [endHeight, hd'] at he
            refine ⟨u, mem_tailFinset.mpr ⟨ha.2, he, ?_⟩, rfl⟩
            simp [xWeight, stepXWeight] at hx; omega
      · refine Finset.sum_eq_zero fun w hw ↦ ?_
        obtain ⟨hpw, hnu⟩ := Finset.mem_filter.mp hw
        obtain ⟨ha, _, hx⟩ := mem_tailFinset.mp hpw
        rcases w with _ | ⟨s, u⟩; · simp [xWeight] at hx
        cases s with
        | U => exact absurd rfl hnu
        | D =>
          rw [AllNonneg, Bool.and_eq_true] at ha
          exact absurd (nonneg_of_allNonneg ha.2) (by simp [stepDelta])
        | M => simp [xWeight, stepXWeight] at hx; omega

private lemma ogf_kleene_eq (d : ℕ) (A B : ℕ → Finset (List ClusterStep))
    (hA : ∀ m w, w ∈ A m → AllNonneg d 0 w = true ∧ endHeight d 0 w = 0 ∧ xWeight d w = m)
    (hB_wt : ∀ m w, w ∈ B m → xWeight d w = m) (hB0 : B 0 = {[]})
    (hB_succ : ∀ n w, w ∈ B (n + 1) ↔ ∃ w₁ w₂, w₁ ∈ A (xWeight d w₁) ∧
      w₂ ∈ B (xWeight d w₂) ∧ xWeight d w₁ + xWeight d w₂ = n ∧ w = .U :: (w₁ ++ .D :: w₂)) :
    ogfOf B = Ring.inverse (1 - PowerSeries.X * ogfOf A) := by
  have hlin : ogfOf B = 1 + PowerSeries.X * (ogfOf A * ogfOf B) := by
    refine PowerSeries.ext fun n ↦ ?_
    rcases n with _ | n
    · simp [ogfOf, hB0, qWeight]
    · simp only [map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false, zero_add,
        PowerSeries.coeff_succ_X_mul]
      rw [sum_mul_antidiag, ogfOf, PowerSeries.coeff_mk]; symm
      refine Finset.sum_bij (fun x _ ↦ .U :: (x.2.1 ++ .D :: x.2.2))
        (fun x hx ↦ ?_) (fun x₁ h1 x₂ h2 heq ↦ ?_) (fun w hw ↦ ?_)
        (fun x _ ↦ by simp [qWeight, qWeight_append])
      · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product] at hx
        have h1x := (hA x.1.1 x.2.1 hx.2.1).2.2; have h2x := hB_wt x.1.2 x.2.2 hx.2.2
        exact (hB_succ n _).mpr ⟨x.2.1, x.2.2, h1x.symm ▸ hx.2.1, h2x.symm ▸ hx.2.2,
          by omega, rfl⟩
      · rcases x₁ with ⟨⟨a₁, b₁⟩, u₁, v₁⟩; rcases x₂ with ⟨⟨a₂, b₂⟩, u₂, v₂⟩
        simp only [List.cons.injEq, true_and] at heq
        simp only [Finset.mem_sigma, Finset.mem_product] at h1 h2
        obtain ⟨h1a, h1e, h1x⟩ := hA a₁ u₁ h1.2.1
        obtain ⟨h2a, h2e, h2x⟩ := hA a₂ u₂ h2.2.1
        have hsp1 := splitFirstHit_append (d := d) (Or.inl rfl) v₁ u₁ 0 h1a h1e
        have hsp2 := splitFirstHit_append (d := d) (Or.inl rfl) v₂ u₂ 0 h2a h2e
        rw [heq, hsp2, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hsp1
        rcases hsp1 with ⟨rfl, -, rfl⟩
        have hb1 := hB_wt b₁ _ h1.2.2; have hb2 := hB_wt b₂ _ h2.2.2
        ext <;> simp_all
      · obtain ⟨w₁, w₂, hw₁, hw₂, hsum, rfl⟩ := (hB_succ n w).mp hw
        exact ⟨⟨(xWeight d w₁, xWeight d w₂), w₁, w₂⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr hsum,
            Finset.mem_product.mpr ⟨hw₁, hw₂⟩⟩, rfl⟩
  have hmul : (1 - PowerSeries.X * ogfOf A) * ogfOf B = 1 := by
    calc (1 - PowerSeries.X * ogfOf A) * ogfOf B
        = ogfOf B - PowerSeries.X * (ogfOf A * ogfOf B) := by ring
      _ = 1 := by (conv_lhs => arg 1; rw [hlin]); ring
  calc ogfOf B
      = Ring.inverse (1 - PowerSeries.X * ogfOf A) *
          ((1 - PowerSeries.X * ogfOf A) * ogfOf B) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ (isUnit_one_sub_X_mul _), one_mul]
    _ = Ring.inverse (1 - PowerSeries.X * ogfOf A) := by rw [hmul, mul_one]

private lemma ogf_q_eq (d : ℕ) : ogfOf (qFinset d) = QSeries d := by
  have hq0 : ∀ e, qFinset e 0 = {[]} := fun e ↦ by
    ext w
    simp only [qFinset, pFinset_zero e, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by subst h; rfl⟩⟩
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [QSeries_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← ogf_pZero_eq]
    refine ogf_kleene_eq 0 (pFinset 0) (qFinset 0)
      (fun _ _ h ↦ mem_tailFinset.mp h)
      (fun _ _ h ↦ (mem_tailFinset.mp (Finset.mem_filter.mp h).1).2.2) (hq0 0) (fun n w ↦ ?_)
    refine ⟨fun hw ↦ ?_, fun ⟨w₁, w₂, hw₁, hw₂, hsum, hw_eq⟩ ↦ ?_⟩
    · obtain ⟨hpw, hmg⟩ := Finset.mem_filter.mp hw
      obtain ⟨ha, he, hx⟩ := mem_tailFinset.mp hpw
      rcases w with _ | ⟨s0, rest⟩; · simp [xWeight] at hx
      cases s0 with
      | D =>
        rw [AllNonneg, Bool.and_eq_true] at ha
        exact absurd (nonneg_of_allNonneg ha.2) (by simp [stepDelta])
      | M => simp [MarkedGeTwo] at hmg
      | U =>
        obtain ⟨w₁, s, w₂, _, hs, rfl, hw₁a, hw₁e, hw₂a, hw₂e⟩ :=
          splitFirstHit_complete 0 0 rest 0 (by simpa [AllNonneg, stepDelta] using ha)
            (by simpa [endHeight, stepDelta] using he)
        have hw₁e' : endHeight 0 0 w₁ = 0 := by simpa using hw₁e
        have he1 : endHeight 0 1 w₁ = 1 := by
          simpa using (endHeight_add 0 1 0 w₁).trans (by rw [hw₁e']; ring)
        simp only [MarkedGeTwo, stepDelta, zero_add, markedGeTwo_append, he1,
          Bool.and_eq_true] at hmg
        rcases hs with rfl | ⟨-, rfl⟩; swap; · simp [MarkedGeTwo] at hmg
        refine ⟨w₁, w₂, mem_tailFinset.mpr ⟨hw₁a, hw₁e, rfl⟩,
          Finset.mem_filter.mpr ⟨mem_tailFinset.mpr ⟨hw₂a, hw₂e, rfl⟩,
            by simpa [MarkedGeTwo, stepDelta] using hmg.2⟩, ?_, rfl⟩
        simp only [xWeight, stepXWeight, xWeight_append] at hx; omega
    · subst hw_eq
      obtain ⟨hw₂p, hw₂m⟩ := Finset.mem_filter.mp hw₂
      obtain ⟨ha, he⟩ := tail_step_props (k := 0) hw₁ hw₂p (Or.inl rfl)
      have hw₁a := (mem_tailFinset.mp hw₁).1; have hw₁e := (mem_tailFinset.mp hw₁).2.1
      have hw₁e' : endHeight 0 0 w₁ = 0 := by simpa using hw₁e
      have he1 : endHeight 0 1 w₁ = 1 := by
        simpa using (endHeight_add 0 1 0 w₁).trans (by rw [hw₁e']; ring)
      refine Finset.mem_filter.mpr ⟨mem_tailFinset.mpr
        ⟨by simpa [AllNonneg, stepDelta] using ha, by simpa [endHeight, stepDelta] using he,
          by simp [xWeight, stepXWeight, xWeight_append, hsum, Nat.add_comm]⟩, ?_⟩
      have hm1 : MarkedGeTwo 0 1 w₁ = true := by
        simpa using markedGeTwo_zero_one_add w₁ 0 hw₁a
      simp [MarkedGeTwo, stepDelta, markedGeTwo_append, he1, hm1, hw₂m]
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have helev0 : elevFinset d 0 = {[]} := by
      ext w
      simp only [elevFinset, pFinset_zero d, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by subst h; rfl⟩⟩
    have helev : ogfOf (elevFinset d) = Ring.inverse (1 - PowerSeries.X * PSeries d) := by
      rw [← ogf_pPos_eq hd]
      refine ogf_kleene_eq d (pFinset d) (elevFinset d)
        (fun _ _ h ↦ mem_tailFinset.mp h)
        (fun _ _ h ↦ (mem_tailFinset.mp (Finset.mem_filter.mp h).1).2.2) helev0 (fun n w ↦ ?_)
      refine ⟨fun hw ↦ ?_, fun ⟨w₁, w₂, hw₁, hw₂, hsum, hw_eq⟩ ↦ ?_⟩
      · obtain ⟨hpw, hmg⟩ := Finset.mem_filter.mp hw
        obtain ⟨ha, he, hx⟩ := mem_tailFinset.mp hpw
        rcases w with _ | ⟨s0, rest⟩; · simp [xWeight] at hx
        cases s0 with
        | D =>
          rw [AllNonneg, Bool.and_eq_true] at ha
          exact absurd (nonneg_of_allNonneg ha.2) (by simp [stepDelta])
        | M => simp [MarkedGeTwo] at hmg
        | U =>
          obtain ⟨w₁, s, w₂, _, hs, rfl, hw₁a, hw₁e, hw₂a, hw₂e⟩ :=
            splitFirstHit_complete d 0 rest 0 (by simpa [AllNonneg, stepDelta] using ha)
              (by simpa [endHeight, stepDelta] using he)
          rcases hs with rfl | ⟨hd0', -⟩; swap; · omega
          have hw₁e' : endHeight d 0 w₁ = 0 := by simpa using hw₁e
          have he2 : endHeight d 2 w₁ = 2 := by
            simpa using (endHeight_add d 2 0 w₁).trans (by rw [hw₁e']; ring)
          have hmg2 : MarkedGeTwo d 1 w₂ = true := by
            simp only [MarkedGeTwo, stepDelta, show (1 : ℤ) + 1 = 2 by ring,
              markedGeTwo_append, he2, Bool.and_eq_true] at hmg
            simpa [MarkedGeTwo, stepDelta] using hmg.2
          refine ⟨w₁, w₂, mem_tailFinset.mpr ⟨hw₁a, hw₁e, rfl⟩,
            Finset.mem_filter.mpr ⟨mem_tailFinset.mpr ⟨hw₂a, hw₂e, rfl⟩, hmg2⟩, ?_, rfl⟩
          simp only [xWeight, stepXWeight, xWeight_append] at hx; omega
      · subst hw_eq
        obtain ⟨hw₂p, hw₂m⟩ := Finset.mem_filter.mp hw₂
        obtain ⟨ha, he⟩ := tail_step_props (k := 0) hw₁ hw₂p (Or.inl rfl)
        have hw₁a := (mem_tailFinset.mp hw₁).1; have hw₁e := (mem_tailFinset.mp hw₁).2.1
        have hw₁e' : endHeight d 0 w₁ = 0 := by simpa using hw₁e
        have he2 : endHeight d 2 w₁ = 2 := by
          simpa using (endHeight_add d 2 0 w₁).trans (by rw [hw₁e']; ring)
        refine Finset.mem_filter.mpr ⟨mem_tailFinset.mpr
          ⟨by simpa [AllNonneg, stepDelta] using ha, by simpa [endHeight, stepDelta] using he,
            by simp [xWeight, stepXWeight, xWeight_append, hsum, Nat.add_comm]⟩, ?_⟩
        have hm2 : MarkedGeTwo d 2 w₁ = true := by
          simpa using markedGeTwo_two_add d w₁ 0 hw₁a
        simp [MarkedGeTwo, stepDelta, show (1 : ℤ) + 1 = 2 by ring, markedGeTwo_append, he2,
          hm2, show (2 : ℤ) + -1 = 1 by ring, hw₂m]
    rw [QSeries_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd0, ← helev]
    refine ogf_kleene_eq d (elevFinset d) (qFinset d)
      (fun _ _ h ↦ mem_tailFinset.mp (Finset.mem_filter.mp h).1)
      (fun _ _ h ↦ (mem_tailFinset.mp (Finset.mem_filter.mp h).1).2.2) (hq0 d) (fun n w ↦ ?_)
    refine ⟨fun hw ↦ ?_, fun ⟨w₁, w₂, hw₁, hw₂, hsum, hw_eq⟩ ↦ ?_⟩
    · obtain ⟨hpw, hmg⟩ := Finset.mem_filter.mp hw
      obtain ⟨ha, he, hx⟩ := mem_tailFinset.mp hpw
      rcases w with _ | ⟨s0, rest⟩; · simp [xWeight] at hx
      cases s0 with
      | D =>
        rw [AllNonneg, Bool.and_eq_true] at ha
        exact absurd (nonneg_of_allNonneg ha.2) (by simp [stepDelta])
      | M => simp [MarkedGeTwo] at hmg
      | U =>
        obtain ⟨w₁, s, w₂, _, hs, rfl, hw₁a, hw₁e, hw₂a, hw₂e⟩ :=
          splitFirstHit_complete d 0 rest 0 (by simpa [AllNonneg, stepDelta] using ha)
            (by simpa [endHeight, stepDelta] using he)
        rcases hs with rfl | ⟨hd0', -⟩; swap; · omega
        have hw₁e' : endHeight d 0 w₁ = 0 := by simpa using hw₁e
        have he1 : endHeight d 1 w₁ = 1 := by
          simpa using (endHeight_add d 1 0 w₁).trans (by rw [hw₁e']; ring)
        simp only [MarkedGeTwo, stepDelta, zero_add, markedGeTwo_append, he1,
          Bool.and_eq_true] at hmg
        refine ⟨w₁, w₂, Finset.mem_filter.mpr ⟨mem_tailFinset.mpr ⟨hw₁a, hw₁e, rfl⟩, hmg.1⟩,
          Finset.mem_filter.mpr ⟨mem_tailFinset.mpr ⟨hw₂a, hw₂e, rfl⟩,
            by simpa [MarkedGeTwo, stepDelta] using hmg.2⟩, ?_, rfl⟩
        simp only [xWeight, stepXWeight, xWeight_append] at hx; omega
    · subst hw_eq
      obtain ⟨hw₁p, hw₁m⟩ := Finset.mem_filter.mp hw₁
      obtain ⟨hw₂p, hw₂m⟩ := Finset.mem_filter.mp hw₂
      obtain ⟨ha, he⟩ := tail_step_props (k := 0) hw₁p hw₂p (Or.inl rfl)
      have hw₁e := (mem_tailFinset.mp hw₁p).2.1
      have hw₁e' : endHeight d 0 w₁ = 0 := by simpa using hw₁e
      have he1 : endHeight d 1 w₁ = 1 := by
        simpa using (endHeight_add d 1 0 w₁).trans (by rw [hw₁e']; ring)
      refine Finset.mem_filter.mpr ⟨mem_tailFinset.mpr
        ⟨by simpa [AllNonneg, stepDelta] using ha, by simpa [endHeight, stepDelta] using he,
          by simp [xWeight, stepXWeight, xWeight_append, hsum, Nat.add_comm]⟩, ?_⟩
      simp [MarkedGeTwo, stepDelta, markedGeTwo_append, he1, hw₁m, hw₂m]

/-! ### Marked Dyck path generating function and factor-distribution series -/

private lemma one_add_X_pow_dduCount (d : ℕ) (ρ : DyckWord) :
    (1 + Polynomial.X : Polynomial ℚ) ^ dduCount d ρ =
      ∑ S ∈ (dduPositions d ρ.toList).powerset, (Polynomial.X : Polynomial ℚ) ^ S.card := by
  rw [dduCount, Finset.sum_powerset_apply_card (fun m ↦ (Polynomial.X : Polynomial ℚ) ^ m),
    add_comm, add_pow]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [nsmul_eq_mul, mul_comm]

/-- Ordinary generating function of Dyck paths weighted by `(1 + q)^{dduCount d ρ} x^{|ρ|}`. -/
theorem dyck_marked_ogf_eq_QSeries (d : ℕ) :
    PowerSeries.mk (fun n ↦ ∑ ρ : {p : DyckWord // p.semilength = n},
      (1 + Polynomial.X : Polynomial ℚ) ^ dduCount d ρ.1) = QSeries d := by
  rw [← ogf_q_eq d]
  refine PowerSeries.ext fun n ↦ ?_
  simp only [ogfOf, PowerSeries.coeff_mk, one_add_X_pow_dduCount]
  rw [← Finset.sum_sigma (Finset.univ : Finset {p : DyckWord // p.semilength = n})
    (fun ρ ↦ (dduPositions d ρ.1.toList).powerset)
    (fun x ↦ (Polynomial.X : Polynomial ℚ) ^ x.2.card)]; symm
  refine Finset.sum_bij
    (fun w hw ↦
      have hpw := (Finset.mem_filter.mp hw).1
      have hmg := (Finset.mem_filter.mp hw).2
      have ha := (mem_tailFinset.mp hpw).1
      have he := (mem_tailFinset.mp hpw).2.1
      have hx := (mem_tailFinset.mp hpw).2.2
      have hpr := expandWord_props d w 0
      have hdyck := (isDyckList_iff (expandWord d w)).mpr
        ⟨by rw [hpr.2.1]; exact (Bool.and_eq_true _ _).mpr ⟨ha, hmg⟩, by rw [hpr.1]; exact he⟩
      ⟨⟨⟨expandWord d w, hdyck.1, hdyck.2⟩, by rw [DyckWord.semilength, hpr.2.2, hx]⟩,
        markedPositions d w⟩)
    (fun w _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_powerset.mpr (markedPositions_subset d w)⟩)
    (fun w₁ _ w₂ _ heq ↦ ?_) (fun ⟨⟨ρ, hsemi⟩, S⟩ hx ↦ ?_)
    (fun w _ ↦ by simp [card_markedPositions])
  · injection heq with hρ hS
    have hexp : expandWord d w₁ = expandWord d w₂ := congrArg (fun x ↦ x.1.toList) hρ
    exact expandWord_markedPositions_inj d hexp hS
  · have hS := Finset.mem_powerset.mp (Finset.mem_sigma.mp hx).2
    obtain ⟨w, hexp, hpos⟩ := exists_clusterWord_of_subset d ρ.toList.length ρ.toList S rfl hS
    have hpr := expandWord_props d w 0
    have hdyck := (isDyckList_iff ρ.toList).mp ⟨ρ.count_U_eq_count_D, ρ.count_D_le_count_U⟩
    rw [← hexp, hpr.1, hpr.2.1, Bool.and_eq_true] at hdyck
    have hw : w ∈ qFinset d n := Finset.mem_filter.mpr ⟨mem_tailFinset.mpr
      ⟨hdyck.1.1, hdyck.2, by rw [← hpr.2.2, hexp, ← DyckWord.semilength, hsemi]⟩, hdyck.1.2⟩
    refine ⟨w, hw, Sigma.ext (Subtype.ext (DyckWord.ext hexp)) ?_⟩
    simpa using hpos

/-- Generating function for the distribution of contiguous `D D U^{d+1}` factors over Dyck paths. -/
theorem dyck_dduFactor_distrib (d : ℕ) :
    PowerSeries.mk (fun n ↦ ∑ ρ : {p : DyckWord // p.semilength = n},
      (Polynomial.X : Polynomial ℚ) ^ dduCount d ρ.1) =
      PowerSeries.map (Polynomial.aeval (Polynomial.X - 1 : Polynomial ℚ)).toRingHom
        (QSeries d) := by
  rw [← dyck_marked_ogf_eq_QSeries d]
  refine PowerSeries.ext fun n ↦ ?_
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_sum, map_pow, map_add, map_one,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  ring_nf

/-- Generating function for `D D U^{d+1}`-avoiding Dyck paths as `Q_d(-1, x)`. -/
theorem dyck_avoiding_dduFactor_ogf (d : ℕ) :
    PowerSeries.mk (fun n ↦
      (Fintype.card {ρ : DyckWord // ρ.semilength = n ∧ ¬ dduFactor d <:+: ρ.toList} : ℚ)) =
      QSeriesAtNegOne d := by
  rw [QSeriesAtNegOne_def, ← dyck_marked_ogf_eq_QSeries d]
  refine PowerSeries.ext fun n ↦ ?_
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_sum, map_pow, map_add, map_one,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
  have hcard : Fintype.card {ρ : DyckWord // ρ.semilength = n ∧ ¬ dduFactor d <:+: ρ.toList} =
      Fintype.card {ρ : {p : DyckWord // p.semilength = n} // ¬ dduFactor d <:+: ρ.1.toList} :=
    Fintype.card_congr
      { toFun := fun ⟨ρ, h1, h2⟩ ↦ ⟨⟨ρ, h1⟩, h2⟩
        invFun := fun ⟨⟨ρ, h1⟩, h2⟩ ↦ ⟨ρ, h1, h2⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [hcard, Fintype.card_subtype]
  symm
  calc ∑ ρ : {p : DyckWord // p.semilength = n}, ((1 : ℚ) + -1) ^ dduCount d ρ.1
      = ∑ ρ : {p : DyckWord // p.semilength = n},
          if ¬ dduFactor d <:+: ρ.1.toList then (1 : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [show (1 : ℚ) + -1 = 0 by ring, zero_pow_eq]
        simp [dduCount_eq_zero_iff]
    _ = ((Finset.univ.filter fun ρ : {p : DyckWord // p.semilength = n} ↦
          ¬ dduFactor d <:+: ρ.1.toList).card : ℚ) := by rw [Finset.sum_boole]

@[simp, grind =]
theorem coeff_QSeriesAtNegOne (d n : ℕ) :
    PowerSeries.coeff n (QSeriesAtNegOne d) =
      (Fintype.card {ρ : DyckWord // ρ.semilength = n ∧ ¬ dduFactor d <:+: ρ.toList} : ℚ) := by
  rw [← dyck_avoiding_dduFactor_ogf d, PowerSeries.coeff_mk]

end Papers.arxiv_2406_12610
