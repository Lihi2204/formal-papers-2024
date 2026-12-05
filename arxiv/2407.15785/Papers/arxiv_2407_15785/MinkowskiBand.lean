module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "Weak
   Freiman isomorphisms and sequencings of small sets", arXiv:2407.15785v2,
   https://arxiv.org/abs/2407.15785v2, DOI: https://doi.org/10.1016/j.disc.2026.115077. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2407_15785.Defs

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dicyclic Groups, Sign Action, and Minkowski Band Compression

Formalization of the first three parts of Section 3.2 of Costa–Della Fiore (`arXiv:2407.15785`):
- Presentation relations on the canonical dicyclic / generalized quaternion group
  `QuaternionGroup m` (Definition 3.6).
- The sign action `dicyclicAction : Multiplicative (ZMod 4) →* MulAut (Multiplicative ℤ)` and
  unconditional verification of `GrahamSubsetConjectureFor (ZMod 4)`
  (Remark 3.7).
- The Minkowski geometry-of-numbers band-compression automorphism lemma on `ZMod (2 * m)`
  (`exists_addEquiv_zmod_two_mul_band_aux` and `exists_addEquiv_zmod_two_mul_band`,
  Lemma 3.8).

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_15785

open Multiplicative (toAdd ofAdd)

/-! ### 1. Dicyclic Group Presentation Relations (Definition 3.6) -/

private lemma q_a_pow {m : ℕ} (i : ZMod (2 * m)) (k : ℕ) :
    (QuaternionGroup.a i : QuaternionGroup m) ^ k =
      QuaternionGroup.a (i * (k : ZMod (2 * m))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, QuaternionGroup.a_mul_a, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

private lemma q_inv_a {m : ℕ} (i : ZMod (2 * m)) :
    (QuaternionGroup.a i : QuaternionGroup m)⁻¹ = QuaternionGroup.a (-i) :=
  inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.a_mul_a, add_neg_cancel,
    QuaternionGroup.a_zero])

private lemma q_a_zpow {m : ℕ} (i : ZMod (2 * m)) (k : ℤ) :
    (QuaternionGroup.a i : QuaternionGroup m) ^ k =
      QuaternionGroup.a (i * (k : ZMod (2 * m))) := by
  cases k with
  | ofNat n => simp [q_a_pow]
  | negSucc n => rw [zpow_negSucc, q_a_pow, q_inv_a]; congr 1; push_cast; ring

/-- Presentation relations of the dicyclic group `QuaternionGroup m` (order `4 * m`, generators
`r = a 1` and `s = xa 0`). -/
theorem quaternionGroup_presentation_relations (m : ℕ) [NeZero m] :
    QuaternionGroup.a 1 * QuaternionGroup.xa 0 =
      QuaternionGroup.xa 0 * (QuaternionGroup.a 1 : QuaternionGroup m)⁻¹ ∧
    QuaternionGroup.xa 0 * QuaternionGroup.a 1 * (QuaternionGroup.xa 0 : QuaternionGroup m)⁻¹ =
      (QuaternionGroup.a 1 : QuaternionGroup m)⁻¹ ∧
    (QuaternionGroup.xa 0 : QuaternionGroup m) ^ 4 = 1 ∧
    (QuaternionGroup.xa 0 : QuaternionGroup m) ^ 2 =
      (QuaternionGroup.a 1 : QuaternionGroup m) ^ m ∧
    Fintype.card (QuaternionGroup m) = 4 * m := by
  refine ⟨?_, ?_, QuaternionGroup.xa_pow_four 0, ?_, QuaternionGroup.card⟩
  · rw [q_inv_a, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a, zero_sub, zero_add]
  · rw [mul_inv_eq_iff_eq_mul, q_inv_a, QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa,
      zero_add, zero_sub, neg_neg]
  · rw [QuaternionGroup.xa_sq, QuaternionGroup.a_one_pow]

/-- The elements `a 1` and `xa 0` generate `QuaternionGroup m`. -/
theorem quaternionGroup_closure_eq_top (m : ℕ) :
    Subgroup.closure ({QuaternionGroup.a 1, QuaternionGroup.xa 0} : Set (QuaternionGroup m)) =
      ⊤ := by
  rw [eq_top_iff]
  rintro (i | i) _
  · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    have ha1 : (QuaternionGroup.a 1 : QuaternionGroup m) ∈
        Subgroup.closure
          ({QuaternionGroup.a 1, QuaternionGroup.xa 0} : Set (QuaternionGroup m)) :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    rw [← one_mul (k : ZMod (2 * m)), ← q_a_zpow]
    exact Subgroup.zpow_mem _ ha1 k
  · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    have ha1 : (QuaternionGroup.a 1 : QuaternionGroup m) ∈
        Subgroup.closure
          ({QuaternionGroup.a 1, QuaternionGroup.xa 0} : Set (QuaternionGroup m)) :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have hxa0 : (QuaternionGroup.xa 0 : QuaternionGroup m) ∈
        Subgroup.closure
          ({QuaternionGroup.a 1, QuaternionGroup.xa 0} : Set (QuaternionGroup m)) :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [← zero_add (k : ZMod (2 * m)), ← QuaternionGroup.xa_mul_a, ← one_mul (k : ZMod (2 * m)),
      ← q_a_zpow]
    exact Subgroup.mul_mem _ hxa0 (Subgroup.zpow_mem _ ha1 k)

/-- Universal property of the dicyclic group `QuaternionGroup m` (Definition 3.6):
any pair `r₀, s₀ : G` satisfying `r₀ * s₀ = s₀ * r₀⁻¹`, `s₀ ^ 4 = 1`, and `s₀ ^ 2 = r₀ ^ m` induces
a unique group homomorphism `QuaternionGroup m →* G` sending `a 1 ↦ r₀` and `xa 0 ↦ s₀`. -/
theorem quaternionGroup_existsUnique_hom (m : ℕ) {G : Type*} [Group G] (r₀ s₀ : G)
    (hrs : r₀ * s₀ = s₀ * r₀⁻¹) (hs4 : s₀ ^ 4 = 1) (hs2 : s₀ ^ 2 = r₀ ^ m) :
    ∃! f : QuaternionGroup m →* G,
      f (QuaternionGroup.a 1) = r₀ ∧ f (QuaternionGroup.xa 0) = s₀ := by
  have hc : r₀ ^ (2 * m) = 1 := by
    rw [mul_comm 2 m, pow_mul, ← hs2, ← pow_mul, hs4]
  have hconj : s₀ * r₀ * s₀⁻¹ = r₀⁻¹ := by
    have hsr : s₀ * r₀ = r₀⁻¹ * s₀ := by
      calc s₀ * r₀
          = r₀⁻¹ * (r₀ * (s₀ * r₀)) := (inv_mul_cancel_left r₀ (s₀ * r₀)).symm
        _ = r₀⁻¹ * (r₀ * s₀ * r₀) := by rw [mul_assoc r₀ s₀ r₀]
        _ = r₀⁻¹ * (s₀ * r₀⁻¹ * r₀) := by rw [hrs]
        _ = r₀⁻¹ * s₀ := by rw [mul_assoc s₀ r₀⁻¹ r₀, inv_mul_cancel, mul_one]
    rw [hsr, mul_inv_cancel_right]
  refine ⟨QuaternionGroup.liftHom hc hs2 hconj,
    ⟨QuaternionGroup.liftHom_a_one hc hs2 hconj, QuaternionGroup.liftHom_xa_zero hc hs2 hconj⟩,
    fun φ ⟨ha, hxa⟩ ↦ QuaternionGroup.liftHom_unique hc hs2 hconj φ ha hxa⟩

/-! ### 2. Dicyclic Sign Action on `ℤ` and `ZMod 4` Sequenceability (Remark 3.7) -/

/-- The action of `Multiplicative (ZMod 4)` on `Multiplicative ℤ` where odd residues act by
inversion `invAut ℤ` and even residues act trivially. -/
def dicyclicAction : Multiplicative (ZMod 4) →* MulAut (Multiplicative ℤ) where
  toFun d := if (toAdd d).val % 2 = 0 then 1 else invAut ℤ
  map_one' := by simp
  map_mul' d₁ d₂ := by
    have hval : (toAdd (d₁ * d₂)).val % 2 = ((toAdd d₁).val + (toAdd d₂).val) % 2 := by
      rw [toAdd_mul, ZMod.val_add]
      omega
    change (if (toAdd (d₁ * d₂)).val % 2 = 0 then (1 : MulAut (Multiplicative ℤ))
        else invAut ℤ) =
      (if (toAdd d₁).val % 2 = 0 then 1 else invAut ℤ) *
        (if (toAdd d₂).val % 2 = 0 then 1 else invAut ℤ)
    rw [hval]
    rcases Nat.mod_two_eq_zero_or_one (toAdd d₁).val with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (toAdd d₂).val with h2 | h2 <;>
      simp [Nat.add_mod, h1, h2, invAut_mul_self]

/-- Unfolding equation for `dicyclicAction`. -/
theorem dicyclicAction_def (d : Multiplicative (ZMod 4)) :
    dicyclicAction d = if (toAdd d).val % 2 = 0 then 1 else invAut ℤ := by
  unfold dicyclicAction
  rfl

/-- Evaluation formula for `dicyclicAction` on elements of `Multiplicative ℤ`. -/
@[simp, grind =]
theorem dicyclicAction_apply (d : Multiplicative (ZMod 4)) (x : Multiplicative ℤ) :
    dicyclicAction d x = if (toAdd d).val % 2 = 0 then x else x⁻¹ := by
  rw [dicyclicAction_def]
  split_ifs <;> simp [invAut_apply]

/-- Evaluating `dicyclicAction` at `ofAdd 0` yields the identity automorphism. -/
@[grind =]
theorem dicyclicAction_ofAdd_zero : dicyclicAction (ofAdd 0) = 1 := by
  rw [dicyclicAction_def]
  simp

/-- Evaluating `dicyclicAction` at `ofAdd 1` yields inversion `invAut ℤ`. -/
@[simp, grind =]
theorem dicyclicAction_ofAdd_one : dicyclicAction (ofAdd 1) = invAut ℤ := by
  rw [dicyclicAction_def]
  have h1 : (1 : ZMod 4).val = 1 := by decide
  simp [h1]

private lemma zmod4_eq_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have hx : ∀ y : ZMod 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
  exact hx x

private lemma mult_zmod4_cases (d : Multiplicative (ZMod 4)) :
    d = 1 ∨ d = ofAdd 1 ∨ d = ofAdd 2 ∨ d = ofAdd 3 := by
  rcases zmod4_eq_cases (toAdd d) with h | h | h | h
  · exact Or.inl (toAdd.injective (by simpa using h))
  · exact Or.inr (Or.inl (toAdd.injective (by simpa using h)))
  · exact Or.inr (Or.inr (Or.inl (toAdd.injective (by simpa using h))))
  · exact Or.inr (Or.inr (Or.inr (toAdd.injective (by simpa using h))))

/-- `dicyclicAction` satisfies Property `(*)`. -/
theorem dicyclicAction_hasSignAction : HasSignAction dicyclicAction := by
  rw [hasSignAction_iff]
  intro d
  rcases mult_zmod4_cases d with rfl | rfl | rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr dicyclicAction_ofAdd_one
  · have h2 : (2 : ZMod 4).val = 2 := by decide
    exact Or.inl (by rw [dicyclicAction_def, toAdd_ofAdd, h2]; simp)
  · have h3 : (3 : ZMod 4).val = 3 := by decide
    exact Or.inr (by rw [dicyclicAction_def, toAdd_ofAdd, h3]; simp)

/-- Graham's subset conjecture holds unconditionally for `ZMod 4`. -/
theorem grahamSubsetConjectureFor_zmod_four : GrahamSubsetConjectureFor (ZMod 4) := by
  rw [grahamSubsetConjectureFor_iff]
  intro A h0
  have hsub : A ⊆ Finset.univ.erase (0 : ZMod 4) := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun hx0 ↦ h0 (hx0 ▸ hx), Finset.mem_univ x⟩
  have hle : A.card ≤ 3 := (Finset.card_le_card hsub).trans (by decide)
  interval_cases hc : A.card
  · rw [Finset.card_eq_zero.mp hc, Finset.coe_empty]
    exact isAddSubsetSequenceable_empty
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
    rw [hx, Finset.coe_singleton]
    exact isAddSubsetSequenceable_singleton x
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
    simp only [Finset.coe_insert, Finset.coe_singleton]
    exact isAddSubsetSequenceable_pair (fun hx0 ↦ h0 (hx0 ▸ Finset.mem_insert_self x _))
      (fun hy0 ↦ h0 (hy0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))) hxy
  · have hA : A = Finset.univ.erase (0 : ZMod 4) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hc]; decide)
    rw [hA, isAddSubsetSequenceable_iff]
    let seq : Fin 3 → ZMod 4 := ![(1 : ZMod 4), 2, 3]
    have hp0 : partialSum seq ⟨0, by decide⟩ = 1 := by rw [partialSum_mk_zero]; rfl
    have hp1 : partialSum seq ⟨1, by decide⟩ = 3 := by rw [partialSum_mk_succ, hp0]; decide
    have hp2 : partialSum seq ⟨2, by decide⟩ = 2 := by rw [partialSum_mk_succ, hp1]; decide
    have hp : ∀ i : Fin 3, partialSum seq i = ![1, 3, 2] i := fun i ↦ by
      fin_cases i <;> [exact hp0; exact hp1; exact hp2]
    refine ⟨3, seq, (isAddSubsetSequencing_iff _ _).mpr ⟨by decide, ?_, ?_, ?_⟩⟩
    · ext x
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, Set.mem_range, and_true, seq]
      rcases zmod4_eq_cases x with rfl | rfl | rfl | rfl
      · refine iff_of_false ?_ (by decide)
        rintro ⟨i, hi⟩; fin_cases i <;> revert hi <;> decide
      · exact iff_of_true ⟨0, rfl⟩ (by decide)
      · exact iff_of_true ⟨1, rfl⟩ (by decide)
      · exact iff_of_true ⟨2, rfl⟩ (by decide)
    · intro i j hij
      rw [hp i, hp j] at hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
    · intro i hi
      fin_cases i
      · rw [hp]; decide
      · rw [hp]; decide
      · exfalso; revert hi; decide

/-! ### 3. Minkowski Band-Compression Automorphism on `ZMod (2 * m)` (Lemma 3.8) -/

/-- Auxiliary parameter-`k` form of the Minkowski band-compression lemma on `ZMod (2 * m)`: for any
`S : Finset (ZMod (2 * m))` with `0 < m`, `S.card ≤ k`, `2 ≤ k`, and every prime factor of `m`
exceeding `k ^ k`, there exists an additive automorphism `α` of `ZMod (2 * m)` fixing `m`,
respecting right multiplication, and mapping `S` into
`[-⌊m / k⌋, ⌊m / k⌋] ∪ (m + [-⌊m / k⌋, ⌊m / k⌋])`. -/
theorem exists_addEquiv_zmod_two_mul_band_aux {m k : ℕ} (hm_pos : 0 < m)
    (S : Finset (ZMod (2 * m))) (hSk : S.card ≤ k) (hk2 : 2 ≤ k)
    (hm : ∀ p ∈ m.primeFactors, k ^ k < p) :
    ∃ α : ZMod (2 * m) ≃+ ZMod (2 * m),
      α (m : ZMod (2 * m)) = (m : ZMod (2 * m)) ∧
      (∀ x y : ZMod (2 * m), α (x * y) = α x * y) ∧
      (∀ x ∈ S, ∃ b : ℤ, |b| ≤ (m / k : ℤ) ∧
        (α x = (b : ZMod (2 * m)) ∨ α x = (m : ZMod (2 * m)) + (b : ZMod (2 * m)))) := by
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨AddEquiv.refl _, rfl, fun _ _ ↦ rfl, fun x _ ↦ ⟨0, ?_, ?_⟩⟩
    · simp only [abs_zero]
      exact Int.ediv_nonneg (by omega) (by omega)
    · fin_cases x
      · exact Or.inl rfl
      · exact Or.inr (by decide)
  by_cases hS0 : S.card = 0
  · rw [Finset.card_eq_zero.mp hS0]
    exact ⟨AddEquiv.refl _, rfl, fun _ _ ↦ rfl, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
  have hm2 : 2 ≤ m := by omega
  have hd1 : 1 ≤ S.card := Nat.pos_of_ne_zero hS0
  set d : ℕ := S.card
  set p : ℕ := m.minFac
  have hp_prime : p.Prime := Nat.minFac_prime hm1
  have hp_dvd : p ∣ m := Nat.minFac_dvd m
  have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hm_pos.ne'⟩
  have hkk_lt_p : k ^ k < p := hm p hp_mem
  have hkk_ge4 : 4 ≤ k ^ k := calc
    4 = 2 ^ 2 := rfl
    _ ≤ k ^ 2 := Nat.pow_le_pow_left hk2 2
    _ ≤ k ^ k := Nat.pow_le_pow_right (by omega) hk2
  have hp5 : 5 ≤ p := by omega
  have h2_ndvd : ¬ 2 ∣ m := fun h2 ↦ by
    have := Nat.minFac_le_of_dvd (by decide) h2
    omega
  have h2m_cop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd
  have : NeZero m := ⟨hm_pos.ne'⟩
  let e : Fin d ≃ S := S.equivFin.symm
  let x : Fin d → ℕ := fun i ↦ (ZMod.castHom (dvd_mul_left m 2) (ZMod m) (e i).1).val
  let T : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun v ↦ Fin.cases (v 0) (fun i ↦ v i.succ - ((x i : ℝ) / (m : ℝ)) * v 0)
      invFun := fun w ↦ Fin.cases (w 0) (fun i ↦ w i.succ + ((x i : ℝ) / (m : ℝ)) * w 0)
      map_add' := fun u v ↦ by
        ext j
        exact Fin.cases (by simp) (fun i ↦ by simp; ring) j
      map_smul' := fun r v ↦ by
        ext j
        exact Fin.cases (by simp [smul_eq_mul]) (fun i ↦ by simp [smul_eq_mul]; ring) j
      left_inv := fun v ↦ by
        ext j
        refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
      right_inv := fun w ↦ by
        ext j
        refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp }
  have hT_zero (v : Fin (d + 1) → ℝ) : T v 0 = v 0 := rfl
  have hT_succ (v : Fin (d + 1) → ℝ) (i : Fin d) :
      T v i.succ = v i.succ - ((x i : ℝ) / (m : ℝ)) * v 0 := rfl
  let b₀ := Pi.basisFun ℝ (Fin (d + 1))
  have hdet : LinearMap.det (T.symm : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ)) = 1 := by
    rw [← LinearMap.det_toMatrix b₀]
    let A := LinearMap.toMatrix b₀ b₀ (T.symm : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ))
    have hA_diag : ∀ j : Fin (d + 1), A j j = 1 := by
      intro j
      dsimp only [A]
      rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
      refine Fin.cases ?_ (fun j₀ ↦ ?_) j
      · change Pi.single (M := fun _ ↦ ℝ) 0 1 0 = 1
        simp
      · change Pi.single (M := fun _ ↦ ℝ) j₀.succ 1 j₀.succ +
          ((x j₀ : ℝ) / (m : ℝ)) * Pi.single (M := fun _ ↦ ℝ) j₀.succ 1 0 = 1
        simp [Fin.succ_ne_zero]
    have hA_off : ∀ {i j : Fin (d + 1)}, j ≠ 0 → i ≠ j → A i j = 0 := by
      intro i j hj hij
      obtain ⟨j₀, rfl⟩ := Fin.exists_succ_eq.mpr hj
      dsimp only [A]
      rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i₀, rfl⟩
      · change Pi.single (M := fun _ ↦ ℝ) j₀.succ 1 0 = 0
        simp [Fin.succ_ne_zero]
      · change Pi.single (M := fun _ ↦ ℝ) j₀.succ 1 i₀.succ +
          ((x i₀ : ℝ) / (m : ℝ)) * Pi.single (M := fun _ ↦ ℝ) j₀.succ 1 0 = 0
        simp [Fin.succ_ne_zero, hij]
    rw [Matrix.det_apply']
    have hsingle : ∀ π : Equiv.Perm (Fin (d + 1)), π ≠ 1 →
        ((Equiv.Perm.sign π : ℝ) * ∏ j, A (π j) j) = 0 := by
      intro π hπ
      have hex : ∃ j : Fin (d + 1), j ≠ 0 ∧ π j ≠ j := by
        by_contra hnone
        push Not at hnone
        apply hπ
        refine Equiv.Perm.ext fun j ↦ ?_
        rw [Equiv.Perm.one_apply]
        by_cases hj : j = 0
        · subst hj
          by_contra h0
          have hπ0 := hnone (π 0) h0
          exact h0 (π.injective hπ0)
        · exact hnone j hj
      obtain ⟨j, hj0, hπj⟩ := hex
      have hprod : (∏ j, A (π j) j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (hA_off hj0 hπj)
      rw [hprod, mul_zero]
    rw [Finset.sum_eq_single 1 (fun π _ hπ ↦ hsingle π hπ) (by simp)]
    simp [hA_diag]
  let r : Fin (d + 1) → ℝ := Fin.cases ((p : ℝ) - 1 / 2) (fun _ ↦ 1 / (k : ℝ))
  let box : Set (Fin (d + 1) → ℝ) := Set.Icc (-r) r
  let s : Set (Fin (d + 1) → ℝ) := T ⁻¹' box
  have hs_symm : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    change T v ∈ box at hv
    change T (-v) ∈ box
    rw [map_neg]
    dsimp only [box] at hv ⊢
    rw [Set.mem_Icc] at hv ⊢
    exact ⟨neg_le_neg hv.2, neg_le.mp hv.1⟩
  have hs_conv : Convex ℝ s := (convex_Icc (-r) r).linear_preimage T.toLinearMap
  have hs_cpt : IsCompact s := by
    have hbox_cpt : IsCompact box := by
      dsimp only [box]
      rw [← Set.pi_univ_Icc]
      exact isCompact_univ_pi fun _ ↦ isCompact_Icc
    rw [show s = T.symm '' box from (Equiv.image_symm_eq_preimage T.toEquiv box).symm]
    have hcont : Continuous (T.symm : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ)) :=
      LinearMap.continuous_of_finiteDimensional _
    exact hbox_cpt.image hcont
  let L := (Submodule.span ℤ (Set.range b₀)).toAddSubgroup
  have : Countable L :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b₀)))
  have hfund : MeasureTheory.IsAddFundamentalDomain L (ZSpan.fundamentalDomain b₀)
      MeasureTheory.volume :=
    ZSpan.isAddFundamentalDomain' b₀ MeasureTheory.volume
  have hfund_vol : MeasureTheory.volume (ZSpan.fundamentalDomain b₀) = 1 := by
    rw [ZSpan.volume_fundamentalDomain b₀]
    have hmat : Matrix.of b₀ = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) := by
      ext i j
      simp [b₀, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hmat, Matrix.det_one, abs_one, ENNReal.ofReal_one]
  have hbox_vol : MeasureTheory.volume box =
      ENNReal.ofReal ((2 * (p : ℝ) - 1) * (2 / (k : ℝ)) ^ d) := by
    rw [Real.volume_Icc_pi, Fin.prod_univ_succ]
    have hp_nn : 0 ≤ 2 * (p : ℝ) - 1 := by
      have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      linarith
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hr0 : r 0 - (-r 0) = 2 * (p : ℝ) - 1 := by
      change ((p : ℝ) - 1 / 2) - (-((p : ℝ) - 1 / 2)) = _
      ring
    have hrs : ∀ i : Fin d, r i.succ - (-r i.succ) = 2 / (k : ℝ) := by
      intro i
      change (1 / (k : ℝ)) - (-(1 / (k : ℝ))) = _
      ring
    simp only [Pi.neg_apply, hr0, hrs, Finset.prod_const, Finset.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hp_nn]
  have hs_vol : MeasureTheory.volume (ZSpan.fundamentalDomain b₀) *
      2 ^ Module.finrank ℝ (Fin (d + 1) → ℝ) ≤ MeasureTheory.volume s := by
    rw [hfund_vol, one_mul, Module.finrank_fin_fun]
    have hpre : MeasureTheory.volume s = MeasureTheory.volume box := by
      change MeasureTheory.volume (T ⁻¹' box) = _
      rw [MeasureTheory.Measure.addHaar_preimage_linearEquiv MeasureTheory.volume T box,
        hdet, abs_one, ENNReal.ofReal_one, one_mul]
    rw [hpre, hbox_vol, show (2 : ENNReal) ^ (d + 1) = ENNReal.ofReal ((2 : ℝ) ^ (d + 1)) by
      rw [ENNReal.ofReal_pow zero_le_two]; norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hkd : (k : ℕ) ^ d ≤ p - 1 := by
      have h1 : k ^ d ≤ k ^ k := Nat.pow_le_pow_right (by omega) hSk
      omega
    have hkd_r : (k : ℝ) ^ d ≤ (p : ℝ) - 1 := by
      have h1 : ((k ^ d : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hkd
      rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one] at h1
      exact h1
    have hp_ineq : 2 * (k : ℝ) ^ d ≤ 2 * (p : ℝ) - 1 := by linarith
    calc (2 : ℝ) ^ (d + 1)
        = 2 * (2 : ℝ) ^ d := by rw [pow_succ']
      _ = 2 * ((k : ℝ) * (2 / (k : ℝ))) ^ d := by rw [mul_div_cancel₀ _ hk_pos.ne']
      _ = (2 * (k : ℝ) ^ d) * (2 / (k : ℝ)) ^ d := by rw [mul_pow]; ring
      _ ≤ (2 * (p : ℝ) - 1) * (2 / (k : ℝ)) ^ d := by
          exact mul_le_mul_of_nonneg_right hp_ineq (by positivity)
  obtain ⟨v, hv_ne, hv_mem⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
      hfund hs_symm hs_conv hs_cpt hs_vol
  have hv_mem' : ∀ j : Fin (d + 1), -r j ≤ T (v : Fin (d + 1) → ℝ) j ∧
      T (v : Fin (d + 1) → ℝ) j ≤ r j := by
    have hbox_mem : T (v : Fin (d + 1) → ℝ) ∈ Set.Icc (-r) r := hv_mem
    rw [Set.mem_Icc, Pi.le_def, Pi.le_def] at hbox_mem
    exact fun j ↦ ⟨hbox_mem.1 j, hbox_mem.2 j⟩
  have hv_span : (v : Fin (d + 1) → ℝ) ∈ Submodule.span ℤ (Set.range b₀) := v.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_span
  obtain ⟨c, hc_eq⟩ := hv_span
  have hvc : ∀ j : Fin (d + 1), (v : Fin (d + 1) → ℝ) j = (c j : ℝ) := by
    intro j
    rw [← hc_eq, Finset.sum_apply]
    simp [b₀, zsmul_eq_mul, Pi.single_apply]
  have hc0_ne : c 0 ≠ 0 := by
    intro hc0
    have hc_all : ∀ j : Fin (d + 1), c j = 0 := by
      intro j
      refine Fin.cases hc0 (fun i ↦ ?_) j
      have hbi := hv_mem' i.succ
      have hTi : T (v : Fin (d + 1) → ℝ) i.succ = (c i.succ : ℝ) := by
        rw [hT_succ, hvc i.succ, hvc 0, hc0, Int.cast_zero, mul_zero, sub_zero]
      rw [hTi] at hbi
      have habs : |(c i.succ : ℝ)| ≤ 1 / (k : ℝ) := abs_le.mpr ⟨hbi.1, hbi.2⟩
      have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hlt : |(c i.succ : ℝ)| < 1 := lt_of_le_of_lt habs (by
        rw [div_lt_one (by linarith)]; linarith)
      have hlt_z : |c i.succ| < 1 := by exact_mod_cast hlt
      rw [abs_lt] at hlt_z
      omega
    apply hv_ne
    ext j
    simp [hvc j, hc_all j]
  have hc0_abs : (c 0).natAbs < p := by
    have hb0 := hv_mem' 0
    rw [hT_zero, hvc 0] at hb0
    have habs : |(c 0 : ℝ)| ≤ (p : ℝ) - 1 / 2 := abs_le.mpr ⟨hb0.1, hb0.2⟩
    have hlt : |(c 0 : ℝ)| < p := by linarith
    have hlt_z : |c 0| < p := by exact_mod_cast hlt
    rw [abs_lt] at hlt_z
    omega
  have hc0_cop : Nat.Coprime (c 0).natAbs m := by
    refine Nat.coprime_of_dvd fun q hqp hqc hqm ↦ ?_
    have hqp_le : p ≤ q := Nat.minFac_le_of_dvd hqp.two_le hqm
    have hqc_pos : 0 < (c 0).natAbs := Int.natAbs_pos.mpr hc0_ne
    have hq_le_c : q ≤ (c 0).natAbs := Nat.le_of_dvd hqc_pos hqc
    omega
  have hc0_unit : IsUnit ((c 0 : ℤ) : ZMod m) := by
    have hu : IsUnit (((c 0).natAbs : ℕ) : ZMod m) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hc0_cop
    rcases Int.natAbs_eq (c 0) with h | h
    · rw [h]; simpa using hu
    · rw [h, Int.cast_neg]; simpa using hu.neg
  let y : Fin d → ℤ := fun i ↦ c 0 * (x i : ℤ) - m * c i.succ
  have hy_abs : ∀ i : Fin d, |y i| ≤ (m / k : ℤ) := by
    intro i
    have hbi := hv_mem' i.succ
    rw [hT_succ, hvc i.succ, hvc 0] at hbi
    have habs : |(c i.succ : ℝ) - ((x i : ℝ) / (m : ℝ)) * (c 0 : ℝ)| ≤ 1 / (k : ℝ) :=
      abs_le.mpr ⟨hbi.1, hbi.2⟩
    have hm_pos_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have hk_pos_r : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hmul : |(y i : ℝ)| ≤ (m : ℝ) / (k : ℝ) := by
      have heq : (y i : ℝ) =
          -((m : ℝ) * ((c i.succ : ℝ) - ((x i : ℝ) / (m : ℝ)) * (c 0 : ℝ))) := by
        simp only [y, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        field_simp [hm_pos_r.ne']
        ring
      rw [heq, abs_neg, abs_mul, abs_of_pos hm_pos_r]
      calc (m : ℝ) * |(c i.succ : ℝ) - ((x i : ℝ) / (m : ℝ)) * (c 0 : ℝ)|
          ≤ (m : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left habs hm_pos_r.le
        _ = (m : ℝ) / (k : ℝ) := by ring
    have hmul_k : |(y i : ℝ)| * (k : ℝ) ≤ (m : ℝ) := (le_div_iff₀ hk_pos_r).mp hmul
    have hmul_z : |y i| * (k : ℤ) ≤ (m : ℤ) := by exact_mod_cast hmul_k
    exact Int.le_ediv_of_mul_le (by exact_mod_cast (by omega : 0 < k)) hmul_z
  have hy_mod : ∀ i : Fin d, ((y i : ℤ) : ZMod m) =
      (c 0 : ZMod m) * ZMod.castHom (dvd_mul_left m 2) (ZMod m) (e i).1 := by
    intro i
    simp only [y, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      sub_zero]
    rw [show ((x i : ℕ) : ZMod m) = ZMod.castHom (dvd_mul_left m 2) (ZMod m) (e i).1 from
      ZMod.natCast_zmod_val _]
  let crt := ZMod.chineseRemainder h2m_cop
  let u₂ : ZMod (2 * m) := crt.symm ((1 : ZMod 2), (c 0 : ZMod m))
  have hu₂_unit : IsUnit u₂ :=
    (Prod.isUnit_iff.mpr ⟨isUnit_one, hc0_unit⟩).map crt.symm.toRingHom.toMonoidHom
  let u := hu₂_unit.unit
  let α : ZMod (2 * m) ≃+ ZMod (2 * m) :=
    { toFun := fun z ↦ (u : ZMod (2 * m)) * z
      invFun := fun z ↦ ((u⁻¹ : (ZMod (2 * m))ˣ) : ZMod (2 * m)) * z
      left_inv := fun z ↦ by
        simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun z ↦ by
        simp only [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      map_add' := mul_add _ }
  have hcrt_int : ∀ a : ℤ, crt (a : ZMod (2 * m)) = ((a : ZMod 2), (a : ZMod m)) := fun a ↦ by
    rw [map_intCast]
    rfl
  have hcrt_m : crt (m : ZMod (2 * m)) = ((1 : ZMod 2), (0 : ZMod m)) := by
    rw [← Int.cast_natCast m, hcrt_int, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self]
    refine Prod.ext ?_ rfl
    have hm_ne : (m : ZMod 2) ≠ 0 := mt (ZMod.natCast_eq_zero_iff m 2).mp h2_ndvd
    have h2_dich : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact h2_dich _ hm_ne
  refine ⟨α, ?_, fun a b ↦ show (u : ZMod (2 * m)) * (a * b) = ((u : ZMod (2 * m)) * a) * b from
      (mul_assoc _ a b).symm, fun z hz ↦ ?_⟩
  · apply crt.injective
    change crt (u₂ * (m : ZMod (2 * m))) = crt (m : ZMod (2 * m))
    rw [map_mul, crt.apply_symm_apply, hcrt_m, Prod.mk_mul_mk, one_mul, mul_zero]
  · let i : Fin d := e.symm ⟨z, hz⟩
    have hze : (e i).1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
    refine ⟨y i, hy_abs i, ?_⟩
    have hcrt_lhs : crt (α z) = ((crt z).1, (c 0 : ZMod m) * (crt z).2) := by
      change crt (u₂ * z) = _
      rw [map_mul, crt.apply_symm_apply, Prod.mk_mul_mk, one_mul]
    have hcrt_z2 : (crt z).2 = ZMod.castHom (dvd_mul_left m 2) (ZMod m) (e i).1 := by
      rw [hze]
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
      rw [hcrt_int, map_intCast]
    have h2_cases : (crt z).1 = (y i : ZMod 2) ∨ (crt z).1 = 1 + (y i : ZMod 2) :=
      (by decide : ∀ a b : ZMod 2, a = b ∨ a = 1 + b) _ _
    rcases h2_cases with h2eq | h2eq
    · left
      apply crt.injective
      rw [hcrt_lhs, hcrt_int, h2eq, hcrt_z2, hy_mod]
    · right
      apply crt.injective
      rw [hcrt_lhs, map_add, hcrt_m, hcrt_int, Prod.mk_add_mk, h2eq, hcrt_z2, hy_mod, zero_add]

/-- For any `S : Finset (ZMod (2 * m))` with `0 < m` such that every prime factor of `m` exceeds
`S.card ^ S.card`, there exists an additive automorphism `α` of `ZMod (2 * m)` fixing `m`,
respecting right multiplication, and mapping `S` into
`[-⌊m / S.card⌋, ⌊m / S.card⌋] ∪ (m + [-⌊m / S.card⌋, ⌊m / S.card⌋])`. -/
theorem exists_addEquiv_zmod_two_mul_band {m : ℕ} (hm_pos : 0 < m)
    (S : Finset (ZMod (2 * m))) (hm : ∀ p ∈ m.primeFactors, S.card ^ S.card < p) :
    ∃ α : ZMod (2 * m) ≃+ ZMod (2 * m),
      α (m : ZMod (2 * m)) = (m : ZMod (2 * m)) ∧
      (∀ x y : ZMod (2 * m), α (x * y) = α x * y) ∧
      (∀ x ∈ S, ∃ b : ℤ, |b| ≤ (m / S.card : ℤ) ∧
        (α x = (b : ZMod (2 * m)) ∨ α x = (m : ZMod (2 * m)) + (b : ZMod (2 * m)))) := by
  by_cases hk2 : 2 ≤ S.card
  · exact exists_addEquiv_zmod_two_mul_band_aux hm_pos S le_rfl hk2 hm
  · have hk1 : S.card ≤ 1 := by omega
    refine ⟨AddEquiv.refl _, rfl, fun _ _ ↦ rfl, fun x hx ↦ ?_⟩
    have hcard_pos : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
    have hcard1 : S.card = 1 := by omega
    simp only [hcard1, Nat.cast_one, Int.ediv_one]
    have : NeZero (2 * m) := ⟨by omega⟩
    by_cases hxle : x.val ≤ m
    · refine ⟨(x.val : ℤ), ?_, Or.inl (by simp)⟩
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast hxle
    · refine ⟨(x.val : ℤ) - 2 * m, ?_, Or.inl ?_⟩
      · have hxlt : x.val < 2 * m := ZMod.val_lt x
        have hm_z : (m : ℤ) < (x.val : ℤ) := by exact_mod_cast lt_of_not_ge hxle
        have hxlt_z : (x.val : ℤ) < 2 * m := by exact_mod_cast hxlt
        rw [abs_le]
        constructor <;> linarith
      · simp only [AddEquiv.refl_apply, Int.cast_sub, Int.cast_natCast, Int.cast_mul,
          Int.cast_ofNat, ZMod.natCast_zmod_val]
        rw [show (2 : ZMod (2 * m)) * m = ((2 * m : ℕ) : ZMod (2 * m)) by push_cast; ring,
          ZMod.natCast_self, sub_zero]

end Papers.arxiv_2407_15785
