module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Golovnev, Zeyu Guo, Pooya Hatami,
   Satyajeet Nagargoje, Chao Yan, "Hilbert Functions and Low-Degree Randomness Extractors",
   arXiv:2405.10277, https://arxiv.org/abs/2405.10277. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2405_10277.DegreeClosure
public import Papers.arxiv_2405_10277.Dispersers
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Full-Hilbert-Dimension Subsets and Covering Probabilities

Formalizes Claim 7.1 (`clm:probability-good subset`) and Lemma 7.2
(`clm:probability-x-in-good-subset`) of Golovnev, Guo, Hatami, Nagargoje, and Yan,
*Hilbert Functions and Low-Degree Randomness Extractors* (`arXiv:2405.10277`):

* `hilbertFunc_insert_of_not_mem_degClosure`: adding a point outside `cl_d(T)` increases
  `h_T(d, 𝔽_2)` by `1`.
* `prob_good_subset_ge` (Claim 7.1, `clm:probability-good subset`): a uniformly random subset
  `T ⊆ S` of size `m = \binom{ℓ}{\le d}` has full Hilbert dimension `h_T(d, 𝔽_2) = m` with
  probability at least `1 - m · 2^ℓ / |S|`.
* `prob_mem_good_subset_bounds` (Lemma 7.2, `clm:probability-x-in-good-subset`): conditioned on
  full Hilbert dimension, every `x ∈ S` lies in `T` with probability in
  `[(1 - δ) m / |S|, (1 - δ)⁻¹ m / |S|]` where `δ = m · 2^ℓ / |S| < 1`.
-/

public section

namespace Papers.arxiv_2405_10277

open Finset
open scoped Cslib.Probability.PMF

section FullHilbertDimension

/-- Empty set has Hilbert function `0`. -/
private theorem hilbertFunc_empty {n : ℕ} (d : ℕ) :
    hilbertFunc (∅ : Set (Fin n → ZMod 2)) d = 0 := by
  rw [hilbertFunc_eq_finrank]
  have : Subsingleton (evalRestrict (∅ : Set (Fin n → ZMod 2)) d) :=
    ⟨fun x y => Subtype.ext (funext fun a => a.2.elim)⟩
  exact Module.finrank_zero_of_subsingleton

/-- Degree-`d` closure of the empty set is empty (constant `1` separates every point). -/
private theorem degClosure_empty {n : ℕ} (d : ℕ) :
    degClosure d (∅ : Set (Fin n → ZMod 2)) = ∅ := by
  ext a
  simp only [mem_degClosure, Set.mem_empty_iff_false, iff_false]
  push Not
  refine ⟨1, by simp, fun x hx => hx.elim, by simp⟩

/-- Adding a point outside the degree-`d` closure increases the Hilbert function by exactly `1`. -/
theorem hilbertFunc_insert_of_not_mem_degClosure {n d : ℕ} {T : Finset (Fin n → ZMod 2)}
    {x : Fin n → ZMod 2} (hx : x ∉ degClosure d (T : Set (Fin n → ZMod 2))) :
    hilbertFunc ((insert x T : Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2)) d =
      hilbertFunc (T : Set (Fin n → ZMod 2)) d + 1 := by
  classical
  let ST : Set (Fin n → ZMod 2) := (T : Set (Fin n → ZMod 2))
  let SxT : Set (Fin n → ZMod 2) := ((insert x T : Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2))
  have hsub : ST ⊆ SxT := by intro y hy; exact Finset.mem_insert_of_mem hy
  have hx_mem : x ∈ SxT := Finset.mem_insert_self x T
  let res : evalRestrict SxT d →ₗ[ZMod 2] evalRestrict ST d :=
    { toFun := fun g =>
        ⟨fun y => g.1 ⟨y.1, hsub y.2⟩, by
          obtain ⟨f, hf, hfg⟩ := mem_evalRestrict.mp g.2
          refine mem_evalRestrict.mpr ⟨f, hf, funext fun y => ?_⟩
          rw [← hfg, restrictEvalLinearMap_apply, restrictEvalLinearMap_apply]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective res := by
    intro g
    obtain ⟨f, hf, hfg⟩ := mem_evalRestrict.mp g.2
    refine ⟨⟨restrictEvalLinearMap SxT f, mem_evalRestrict.mpr ⟨f, hf, rfl⟩⟩, ?_⟩
    apply Subtype.ext; ext ⟨y, hy⟩
    change restrictEvalLinearMap SxT f ⟨y, hsub hy⟩ = g.1 ⟨y, hy⟩
    rw [← hfg, restrictEvalLinearMap_apply, restrictEvalLinearMap_apply]
  let evX : LinearMap.ker res →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun g => g.1.1 ⟨x, hx_mem⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hevX_inj : Function.Injective evX := by
    intro g₁ g₂ h
    apply Subtype.ext; apply Subtype.ext
    ext ⟨y, hy⟩
    have hmem : y = x ∨ y ∈ T := Finset.mem_insert.mp hy
    rcases hmem with rfl | hyT
    · exact h
    · have h1 : (res g₁.1).1 ⟨y, hyT⟩ = 0 := by rw [LinearMap.mem_ker.mp g₁.2]; rfl
      have h2 : (res g₂.1).1 ⟨y, hyT⟩ = 0 := by rw [LinearMap.mem_ker.mp g₂.2]; rfl
      exact h1.trans h2.symm
  have hevX_surj : Function.Surjective evX := by
    rw [mem_degClosure] at hx
    push Not at hx
    obtain ⟨f, hfdeg, hfT, hfx⟩ := hx
    have hfx1 : MvPolynomial.eval x f = 1 := by
      generalize MvPolynomial.eval x f = z at hfx ⊢
      fin_cases z
      · exact absurd rfl hfx
      · rfl
    let g₁ : LinearMap.ker res :=
      ⟨⟨restrictEvalLinearMap SxT f, mem_evalRestrict.mpr ⟨f, hfdeg, rfl⟩⟩, by
        rw [LinearMap.mem_ker]
        apply Subtype.ext; ext ⟨y, hy⟩
        change restrictEvalLinearMap SxT f ⟨y, hsub hy⟩ = 0
        rw [restrictEvalLinearMap_apply]
        exact hfT y hy⟩
    intro c
    fin_cases c
    · exact ⟨0, rfl⟩
    · refine ⟨g₁, ?_⟩
      change restrictEvalLinearMap SxT f ⟨x, hx_mem⟩ = 1
      rw [restrictEvalLinearMap_apply]
      exact hfx1
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker res) = 1 := by
    have heq := LinearEquiv.ofBijective evX ⟨hevX_inj, hevX_surj⟩
    rw [heq.finrank_eq, Module.finrank_self]
  have hrk := LinearMap.finrank_range_add_finrank_ker res
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker_dim] at hrk
  rw [hilbertFunc_eq_finrank, hilbertFunc_eq_finrank]
  exact hrk.symm

/-- `InjTuple S m`: injective `m`-tuples with entries in `S`. -/
private def injTuple {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (m : ℕ) :
    Finset (Fin m → α) :=
  Finset.univ.filter fun a => (∀ j : Fin m, a j ∈ S) ∧ Function.Injective a

private theorem card_injTuple {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (m : ℕ) :
    (injTuple S m).card = S.card.descFactorial m := by
  induction m with
  | zero =>
    have h1 : injTuple S 0 = {Fin.elim0} := by
      ext a
      simp only [injTuple, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ => funext fun j => j.elim0, fun _ => ⟨fun j => j.elim0, fun i => i.elim0⟩⟩
    rw [h1, Finset.card_singleton, Nat.descFactorial_zero]
  | succ m ih =>
    let proj : (Fin (m + 1) → α) → (Fin m → α) := fun a j => a j.castSucc
    have hmaps : ∀ a ∈ injTuple S (m + 1), proj a ∈ injTuple S m := by
      intro a ha
      have ha' := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun j => ha'.1 j.castSucc, ha'.2.comp (Fin.castSucc_injective m)⟩⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.descFactorial_succ, mul_comm, ← ih,
      ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := (Finset.mem_filter.mp ha).2
    let rem : Finset α := S \ Finset.univ.image a
    have hsub : Finset.univ.image a ⊆ S := by
      intro y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact ha'.1 j
    have himg : (Finset.univ.image a).card = m := by
      rw [Finset.card_image_of_injective _ ha'.2, Finset.card_univ, Fintype.card_fin]
    have hrem : rem.card = S.card - m := by
      rw [Finset.card_sdiff_of_subset hsub, himg]
    rw [← hrem]
    refine Finset.card_bij (fun b _ => b (Fin.last m)) ?_ ?_ ?_
    · intro b hb
      have hb' := Finset.mem_filter.mp hb
      have hb1 := (Finset.mem_filter.mp hb'.1).2
      refine Finset.mem_sdiff.mpr ⟨hb1.1 (Fin.last m), ?_⟩
      intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have heq : b j.castSucc = b (Fin.last m) := (congrFun hb'.2 j).trans hj
      exact Fin.castSucc_ne_last j (hb1.2 heq)
    · intro b₁ hb₁ b₂ hb₂ hlast
      have h1 := (Finset.mem_filter.mp hb₁).2
      have h2 := (Finset.mem_filter.mp hb₂).2
      ext j
      refine Fin.lastCases hlast (fun k => (congrFun h1 k).trans (congrFun h2 k).symm) j
    · intro y hy
      have hy' := Finset.mem_sdiff.mp hy
      refine ⟨Fin.snoc a y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨?_, ?_⟩⟩, ?_⟩, by simp⟩
      · intro j
        exact Fin.lastCases (by simpa [Fin.snoc_last] using hy'.1)
          (fun k => by simpa [Fin.snoc_castSucc] using ha'.1 k) j
      · intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun _ => rfl) (fun j' hij' => ?_) j
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij'
          exact absurd (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hij'.symm⟩) hy'.2
        · refine Fin.lastCases (fun hij' => ?_) (fun j' hij' => ?_) j
          · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij'
            exact absurd (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hij'⟩) hy'.2
          · simp only [Fin.snoc_castSucc] at hij'
            exact congrArg Fin.castSucc (ha'.2 hij')
      · ext k; simp [proj, Fin.snoc_castSucc]

private theorem card_injTuple_filter_image {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (m : ℕ) (P : Finset α → Prop) [DecidablePred P] :
    ((injTuple S m).filter fun a => P (Finset.univ.image a)).card =
      ((S.powersetCard m).filter P).card * m.factorial := by
  have hmaps : ∀ a ∈ (injTuple S m).filter (fun a => P (Finset.univ.image a)),
      Finset.univ.image a ∈ (S.powersetCard m).filter P := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    have ha1 := (Finset.mem_filter.mp ha'.1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ha'.2⟩
    · intro y hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact ha1.1 j
    · rw [Finset.card_image_of_injective _ ha1.2, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hT_sub : T ⊆ S := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
  have hT_card : T.card = m := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
  have hT_P : P T := (Finset.mem_filter.mp hT).2
  have hEq : (((injTuple S m).filter fun a => P (Finset.univ.image a)).filter
      fun a => Finset.univ.image a = T) = injTuple T m := by
    ext a
    simp only [Finset.mem_filter, injTuple, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨_, hinj⟩, _⟩, himg⟩
      refine ⟨fun j => ?_, hinj⟩
      rw [← himg]; exact Finset.mem_image_of_mem a (Finset.mem_univ j)
    · rintro ⟨haT, hinj⟩
      have himg : Finset.univ.image a = T := by
        refine Finset.eq_of_subset_of_card_le (fun y hy => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact haT j) ?_
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hT_card]
      exact ⟨⟨⟨fun j => hT_sub (haT j), hinj⟩, himg ▸ hT_P⟩, himg⟩
  rw [hEq, card_injTuple, hT_card, Nat.descFactorial_self]

private theorem card_injTuple_zero_eq_filter_image {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {m : ℕ} (hm : 1 ≤ m) (x : α)
    (P : Finset α → Prop) [DecidablePred P] :
    ((injTuple S m).filter fun a => a ⟨0, hm⟩ = x ∧ P (Finset.univ.image a)).card =
      ((S.powersetCard m).filter fun T => x ∈ T ∧ P T).card * (m - 1).factorial := by
  have hmaps : ∀ a ∈ (injTuple S m).filter (fun a => a ⟨0, hm⟩ = x ∧ P (Finset.univ.image a)),
      Finset.univ.image a ∈ (S.powersetCard m).filter (fun T => x ∈ T ∧ P T) := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    have ha1 := (Finset.mem_filter.mp ha'.1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ha'.2.2⟩
    · intro y hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact ha1.1 j
    · rw [Finset.card_image_of_injective _ ha1.2, Finset.card_univ, Fintype.card_fin]
    · exact Finset.mem_image.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, ha'.2.1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hT_sub : T ⊆ S := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
  have hT_card : T.card = m := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
  have hxT : x ∈ T := (Finset.mem_filter.mp hT).2.1
  have hTP : P T := (Finset.mem_filter.mp hT).2.2
  have hTe_card : (T.erase x).card = m - 1 := by
    rw [Finset.card_erase_of_mem hxT, hT_card]
  have hcard_inj := card_injTuple (T.erase x) (m - 1)
  rw [hTe_card, Nat.descFactorial_self] at hcard_inj
  rw [← hcard_inj]
  refine Finset.card_bij (fun a _ (j : Fin (m - 1)) => a ⟨j.val + 1, by omega⟩) ?_ ?_ ?_
  · intro a ha
    have ha' := Finset.mem_filter.mp ha
    have ha1 := Finset.mem_filter.mp ha'.1
    have ha_inj := (Finset.mem_filter.mp ha1.1).2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun j => ?_, ?_⟩⟩
    · refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro heq
        have hidx := ha_inj (heq.trans ha1.2.1.symm)
        have hval := congrArg Fin.val hidx
        dsimp at hval; omega
      · have hmem : a ⟨j.val + 1, by omega⟩ ∈ Finset.univ.image a :=
          Finset.mem_image_of_mem a (Finset.mem_univ _)
        rwa [ha'.2] at hmem
    · intro j₁ j₂ h
      have hidx := ha_inj h
      have hval := congrArg Fin.val hidx
      dsimp at hval
      exact Fin.ext (by omega)
  · intro a₁ ha₁ a₂ ha₂ h
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).2.1
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).2.1
    ext j
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hj : j = ⟨0, hm⟩ := Fin.ext hj0
      rw [hj, h1, h2]
    · have hj : j = ⟨(j.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj]
      exact congrFun h ⟨j.val - 1, by omega⟩
  · intro b hb
    have hb' := (Finset.mem_filter.mp hb).2
    let a : Fin m → α := fun j =>
      if hj : j.val = 0 then x else b ⟨j.val - 1, by omega⟩
    have ha_inj : Function.Injective a := by
      intro i j hij
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (hi0.trans hj0.symm)
      · simp only [a, hi0, hj0, ↓reduceDIte] at hij
        exact absurd hij.symm (Finset.mem_erase.mp (hb'.1 _)).1
      · simp only [a, hi0, hj0, ↓reduceDIte] at hij
        exact absurd hij (Finset.mem_erase.mp (hb'.1 _)).1
      · simp only [a, hi0, hj0, ↓reduceDIte] at hij
        have hidx := hb'.2 hij
        have hval := congrArg Fin.val hidx
        dsimp at hval
        exact Fin.ext (by omega)
    have ha_img : Finset.univ.image a = T := by
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        by_cases hj0 : j.val = 0
        · simp [a, hj0, hxT]
        · simp only [a, hj0, ↓reduceDIte]
          exact Finset.erase_subset x T (hb'.1 _)
      · rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin, hT_card]
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨fun j => hT_sub (ha_img ▸ Finset.mem_image_of_mem a (Finset.mem_univ j)),
        ha_inj⟩⟩, ⟨by simp [a], ha_img ▸ hTP⟩⟩, ha_img⟩, funext fun j => ?_⟩
    have hne : j.val + 1 ≠ 0 := by omega
    simp only [a, hne, ↓reduceDIte]
    exact congrArg b (Fin.ext (Nat.add_sub_cancel j.val 1))

/-- If every step of an injective tuple `a : Fin m → 𝔽_2^n` avoids the degree-`d` closure of its
prefix, then `h_{image a}(d, 𝔽_2) = m`. -/
private theorem hilbertFunc_image_eq_of_step_avoid {n d m : ℕ}
    (a : Fin m → (Fin n → ZMod 2))
    (hstep : ∀ t : Fin m,
      a t ∉ degClosure d (((Finset.univ.filter fun s : Fin m => s < t).image a : Finset _) : Set _))
        :
    hilbertFunc ((Finset.univ.image a : Finset _) : Set (Fin n → ZMod 2)) d = m := by
  suffices ∀ k : ℕ, (hk : k ≤ m) →
      hilbertFunc (((Finset.univ.filter fun s : Fin m => s.val < k).image a :
        Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2)) d = k by
    have h := this m le_rfl
    have huniv : (Finset.univ.filter fun s : Fin m => s.val < m) = Finset.univ := by
      ext s; simp
    rwa [huniv] at h
  intro k
  induction k with
  | zero =>
    intro _
    have hemp : (Finset.univ.filter fun s : Fin m => s.val < 0).image a = ∅ := by simp
    rw [hemp, Finset.coe_empty, hilbertFunc_empty]
  | succ k ih =>
    intro hk
    let tk : Fin m := ⟨k, hk⟩
    have hprev : (Finset.univ.filter fun s : Fin m => s.val < k + 1).image a =
        insert (a tk) ((Finset.univ.filter fun s : Fin m => s.val < k).image a) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨s, hs, rfl⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hlt
        · left; rfl
        · right; exact ⟨s, hlt, rfl⟩
      · rintro (rfl | ⟨s, hs, rfl⟩)
        · exact ⟨tk, by simp [tk], rfl⟩
        · exact ⟨s, by omega, rfl⟩
    have hfilt_eq : (Finset.univ.filter fun s : Fin m => s < tk) =
        Finset.univ.filter fun s : Fin m => s.val < k := by
      ext s; simp [Fin.lt_def, tk]
    rw [hprev, hilbertFunc_insert_of_not_mem_degClosure (hfilt_eq ▸ hstep tk),
      ih (Nat.le_of_succ_le hk)]

/-- Counting injective tuples that land in the degree-`d` closure of their prefix at index `t`. -/
private theorem card_badAt_le {n d ℓ : ℕ} (S : Finset (Fin n → ZMod 2))
    (t : Fin (chooseLe ℓ d)) :
    ({a : Fin (chooseLe ℓ d) → (Fin n → ZMod 2) |
      a ∈ injTuple S (chooseLe ℓ d) ∧
      a t ∈ degClosure d
        (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)}).ncard ≤
      S.card.descFactorial t.val * (2 ^ ℓ - t.val) *
        (S.card - t.val - 1).descFactorial (chooseLe ℓ d - 1 - t.val) := by
  classical
  let m := chooseLe ℓ d
  let Bad := (injTuple S m).filter fun a : Fin m → (Fin n → ZMod 2) =>
    a t ∈ degClosure d (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)
  have hnc : ({a : Fin m → (Fin n → ZMod 2) |
        a ∈ injTuple S m ∧
        a t ∈ degClosure d
          (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)}).ncard =
      Bad.card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext a; simp [Bad]
  change ({a : Fin m → (Fin n → ZMod 2) |
      a ∈ injTuple S m ∧
      a t ∈ degClosure d
        (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)}).ncard ≤
    S.card.descFactorial t.val * (2 ^ ℓ - t.val) *
      (S.card - t.val - 1).descFactorial (m - 1 - t.val)
  rw [hnc]
  -- Step 1: Fiberwise over the prefix of length `t.val`.
  let pref (a : Fin m → (Fin n → ZMod 2)) : Fin t.val → (Fin n → ZMod 2) :=
    fun j => a ⟨j.val, lt_trans j.isLt t.isLt⟩
  have hmaps1 : ∀ a ∈ Bad, pref a ∈ injTuple S t.val := by
    intro a ha
    have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun j => ha1.1 _, fun j₁ j₂ h => ?_⟩⟩
    have := congrArg Fin.val (ha1.2 h); exact Fin.ext (by dsimp at this; exact this)
  rw [Finset.card_eq_sum_card_fiberwise hmaps1]
  have hterm : ∀ p ∈ injTuple S t.val,
      (Bad.filter fun a => pref a = p).card ≤
        (2 ^ ℓ - t.val) * (S.card - t.val - 1).descFactorial (m - 1 - t.val) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    let Pset : Finset (Fin n → ZMod 2) := Finset.univ.image p
    have hPcard : Pset.card = t.val := by
      rw [Finset.card_image_of_injective _ hp'.2, Finset.card_univ, Fintype.card_fin]
    have hPsub : Pset ⊆ S := by
      intro y hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact hp'.1 j
    let Cand : Finset (Fin n → ZMod 2) :=
      (S \ Pset).filter fun y => y ∈ degClosure d (Pset : Set (Fin n → ZMod 2))
    have hCand_card : Cand.card ≤ 2 ^ ℓ - t.val := by
      have hcl_lt : (degClosure d (Pset : Set (Fin n → ZMod 2))).ncard < 2 ^ ℓ :=
        card_degClosure_lt_two_pow (hPcard.symm ▸ t.isLt)
      let ClFin : Finset (Fin n → ZMod 2) :=
        Finset.univ.filter fun y => y ∈ degClosure d (Pset : Set (Fin n → ZMod 2))
      have hCl_card : ClFin.card < 2 ^ ℓ := by
        have hnc : ClFin.card = (degClosure d (Pset : Set (Fin n → ZMod 2))).ncard := by
          rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
          congr 1; ext y; simp [ClFin]
        omega
      have hP_sub_Cl : Pset ⊆ ClFin := fun y hy =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_degClosure d _ hy⟩
      have hCand_sub : Cand ⊆ ClFin \ Pset := by
        intro y hy
        have hy' := Finset.mem_filter.mp hy
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'.2⟩,
          (Finset.mem_sdiff.mp hy'.1).2⟩
      have h1 := Finset.card_le_card hCand_sub
      rw [Finset.card_sdiff_of_subset hP_sub_Cl, hPcard] at h1
      omega
    have hmaps2 : ∀ a ∈ Bad.filter (fun a => pref a = p), a t ∈ Cand := by
      intro a ha
      have ha1 := Finset.mem_filter.mp ha
      have haB := Finset.mem_filter.mp ha1.1
      have ha_inj := (Finset.mem_filter.mp haB.1).2
      have himg_eq : (Finset.univ.filter fun s : Fin m => s < t).image a = Pset := by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Pset]
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact ⟨⟨s.val, hs⟩, (congrFun ha1.2 ⟨s.val, hs⟩).symm⟩
        · rintro ⟨j, rfl⟩
          exact ⟨⟨j.val, lt_trans j.isLt t.isLt⟩, j.isLt, congrFun ha1.2 j⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha_inj.1 t, ?_⟩, himg_eq ▸ haB.2⟩
      intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have heq : a ⟨j.val, lt_trans j.isLt t.isLt⟩ = a t := (congrFun ha1.2 j).trans hj
      have hval := congrArg Fin.val (ha_inj.2 heq)
      dsimp at hval; omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps2]
    have hterm2 : ∀ y ∈ Cand,
        ((Bad.filter fun a => pref a = p).filter fun a => a t = y).card ≤
          (S.card - t.val - 1).descFactorial (m - 1 - t.val) := by
      intro y hy
      have hyS : y ∈ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1
      have hyNotP : y ∉ Pset := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2
      let Rem : Finset (Fin n → ZMod 2) := S \ insert y Pset
      have hRem_card : Rem.card = S.card - t.val - 1 := by
        have hsub : insert y Pset ⊆ S := Finset.insert_subset hyS hPsub
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hyNotP, hPcard]; omega
      rw [← hRem_card, ← card_injTuple Rem (m - 1 - t.val)]
      refine Finset.card_le_card_of_injOn
        (fun a (j : Fin (m - 1 - t.val)) => a ⟨t.val + 1 + j.val, by omega⟩) ?_ ?_
      · intro a ha
        have ha1 := Finset.mem_filter.mp ha
        have ha2 := Finset.mem_filter.mp ha1.1
        have ha_inj := (Finset.mem_filter.mp (Finset.mem_filter.mp ha2.1).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun j => ?_, fun j₁ j₂ h => ?_⟩⟩
        · refine Finset.mem_sdiff.mpr ⟨ha_inj.1 _, ?_⟩
          intro hmem
          rcases Finset.mem_insert.mp hmem with heq | hP
          · have hval := congrArg Fin.val (ha_inj.2 (heq.trans ha1.2.symm))
            dsimp at hval; omega
          · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hP
            have hval := congrArg Fin.val
              (ha_inj.2 (hk.symm.trans (congrFun ha2.2 k).symm))
            dsimp at hval; omega
        · have hval := congrArg Fin.val (ha_inj.2 h)
          dsimp at hval; exact Fin.ext (by omega)
      · intro a₁ ha₁ a₂ ha₂ h
        have h1t := (Finset.mem_filter.mp ha₁).2
        have h2t := (Finset.mem_filter.mp ha₂).2
        have h1p := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).2
        have h2p := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).2
        funext idx
        rcases lt_trichotomy idx.val t.val with hlt | heq | hgt
        · exact (congrFun h1p ⟨idx.val, hlt⟩).trans (congrFun h2p ⟨idx.val, hlt⟩).symm
        · have : idx = t := Fin.ext heq
          rw [this, h1t, h2t]
        · have hidx : idx = ⟨t.val + 1 + (idx.val - t.val - 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx]
          exact congrFun h ⟨idx.val - t.val - 1, by omega⟩
    calc ∑ y ∈ Cand, ((Bad.filter fun a => pref a = p).filter fun a => a t = y).card
        ≤ ∑ _y ∈ Cand, (S.card - t.val - 1).descFactorial (m - 1 - t.val) :=
          Finset.sum_le_sum hterm2
      _ = Cand.card * (S.card - t.val - 1).descFactorial (m - 1 - t.val) := by simp
      _ ≤ (2 ^ ℓ - t.val) * (S.card - t.val - 1).descFactorial (m - 1 - t.val) :=
          Nat.mul_le_mul_right _ hCand_card
  calc ∑ p ∈ injTuple S t.val, (Bad.filter fun a => pref a = p).card
      ≤ ∑ _p ∈ injTuple S t.val,
          (2 ^ ℓ - t.val) * (S.card - t.val - 1).descFactorial (m - 1 - t.val) :=
        Finset.sum_le_sum hterm
    _ = S.card.descFactorial t.val *
          ((2 ^ ℓ - t.val) * (S.card - t.val - 1).descFactorial (m - 1 - t.val)) := by
        rw [Finset.sum_const, smul_eq_mul, card_injTuple]
    _ = S.card.descFactorial t.val * (2 ^ ℓ - t.val) *
          (S.card - t.val - 1).descFactorial (m - 1 - t.val) := by ring

/-- Same bound as `card_badAt_le` conditioned on `a 0 = x` for `t.val ≥ 1`. -/
private theorem card_badAt_given_zero_le {n d ℓ : ℕ} (S : Finset (Fin n → ZMod 2))
    {x : Fin n → ZMod 2} (hx : x ∈ S) (hm : 1 ≤ chooseLe ℓ d)
    (t : Fin (chooseLe ℓ d)) (ht : 1 ≤ t.val) :
    ({a : Fin (chooseLe ℓ d) → (Fin n → ZMod 2) |
      a ∈ injTuple S (chooseLe ℓ d) ∧
      a ⟨0, hm⟩ = x ∧
      a t ∈ degClosure d
        (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)}).ncard ≤
      (S.card - 1).descFactorial (t.val - 1) * (2 ^ ℓ - t.val) *
        (S.card - t.val - 1).descFactorial (chooseLe ℓ d - 1 - t.val) := by
  classical
  let m := chooseLe ℓ d
  let Bad := (injTuple S m).filter fun a : Fin m → (Fin n → ZMod 2) =>
    a ⟨0, hm⟩ = x ∧
    a t ∈ degClosure d (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)
  have hnc : ({a : Fin m → (Fin n → ZMod 2) |
        a ∈ injTuple S m ∧ a ⟨0, hm⟩ = x ∧
        a t ∈ degClosure d
          (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)}).ncard =
      Bad.card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext a; simp [Bad]
  change ({a : Fin m → (Fin n → ZMod 2) |
      a ∈ injTuple S m ∧ a ⟨0, hm⟩ = x ∧
      a t ∈ degClosure d
        (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)}).ncard ≤
    (S.card - 1).descFactorial (t.val - 1) * (2 ^ ℓ - t.val) *
      (S.card - t.val - 1).descFactorial (m - 1 - t.val)
  rw [hnc]
  let pref (a : Fin m → (Fin n → ZMod 2)) : Fin (t.val - 1) → (Fin n → ZMod 2) :=
    fun j => a ⟨j.val + 1, by omega⟩
  have hmaps1 : ∀ a ∈ Bad, pref a ∈ injTuple (S.erase x) (t.val - 1) := by
    intro a ha
    have ha1 := Finset.mem_filter.mp ha
    have ha_inj := (Finset.mem_filter.mp ha1.1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun j => ?_, fun j₁ j₂ h => ?_⟩⟩
    · refine Finset.mem_erase.mpr ⟨?_, ha_inj.1 _⟩
      intro heq
      have hval := congrArg Fin.val (ha_inj.2 (heq.trans ha1.2.1.symm))
      dsimp at hval; omega
    · have hval := congrArg Fin.val (ha_inj.2 h)
      dsimp at hval; exact Fin.ext (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps1]
  have hterm : ∀ p ∈ injTuple (S.erase x) (t.val - 1),
      (Bad.filter fun a => pref a = p).card ≤
        (2 ^ ℓ - t.val) * (S.card - t.val - 1).descFactorial (m - 1 - t.val) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    let Pset : Finset (Fin n → ZMod 2) := insert x (Finset.univ.image p)
    have hxNotP : x ∉ Finset.univ.image p := by
      intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      exact (Finset.mem_erase.mp (hp'.1 j)).1 hj
    have hPcard : Pset.card = t.val := by
      rw [Finset.card_insert_of_notMem hxNotP, Finset.card_image_of_injective _ hp'.2,
        Finset.card_univ, Fintype.card_fin]
      omega
    have hPsub : Pset ⊆ S := Finset.insert_subset hx (fun y hy => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.erase_subset x S (hp'.1 j))
    let Cand : Finset (Fin n → ZMod 2) :=
      (S \ Pset).filter fun y => y ∈ degClosure d (Pset : Set (Fin n → ZMod 2))
    have hCand_card : Cand.card ≤ 2 ^ ℓ - t.val := by
      have hcl_lt : (degClosure d (Pset : Set (Fin n → ZMod 2))).ncard < 2 ^ ℓ :=
        card_degClosure_lt_two_pow (hPcard.symm ▸ t.isLt)
      let ClFin : Finset (Fin n → ZMod 2) :=
        Finset.univ.filter fun y => y ∈ degClosure d (Pset : Set (Fin n → ZMod 2))
      have hCl_card : ClFin.card < 2 ^ ℓ := by
        have hnc : ClFin.card = (degClosure d (Pset : Set (Fin n → ZMod 2))).ncard := by
          rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
          congr 1; ext y; simp [ClFin]
        omega
      have hP_sub_Cl : Pset ⊆ ClFin := fun y hy =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_degClosure d _ hy⟩
      have hCand_sub : Cand ⊆ ClFin \ Pset := fun y hy => by
        have hy' := Finset.mem_filter.mp hy
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'.2⟩,
          (Finset.mem_sdiff.mp hy'.1).2⟩
      have h1 := Finset.card_le_card hCand_sub
      rw [Finset.card_sdiff_of_subset hP_sub_Cl, hPcard] at h1
      omega
    have hmaps2 : ∀ a ∈ Bad.filter (fun a => pref a = p), a t ∈ Cand := by
      intro a ha
      have ha1 := Finset.mem_filter.mp ha
      have haB := Finset.mem_filter.mp ha1.1
      have ha_inj := (Finset.mem_filter.mp haB.1).2
      have himg_eq : (Finset.univ.filter fun s : Fin m => s < t).image a = Pset := by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Pset,
          Finset.mem_insert]
        constructor
        · rintro ⟨s, hs, rfl⟩
          rcases Nat.eq_zero_or_pos s.val with hs0 | hspos
          · left; have : s = ⟨0, hm⟩ := Fin.ext hs0; rw [this, haB.2.1]
          · right
            refine ⟨⟨s.val - 1, by omega⟩, ?_⟩
            have h1 := congrFun ha1.2 ⟨s.val - 1, by omega⟩
            have hs_eq : (⟨(s.val - 1) + 1, by omega⟩ : Fin m) = s := Fin.ext (by dsimp; omega)
            exact h1.symm.trans (congrArg a hs_eq)
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨⟨0, hm⟩, Fin.lt_def.mpr ht, haB.2.1⟩
          · exact ⟨⟨j.val + 1, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), congrFun ha1.2 j⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha_inj.1 t, ?_⟩, himg_eq ▸ haB.2.2⟩
      intro hmem
      rcases Finset.mem_insert.mp hmem with heq | himg
      · have hval := congrArg Fin.val (ha_inj.2 (heq.trans haB.2.1.symm))
        dsimp at hval; omega
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp himg
        have hval := congrArg Fin.val (ha_inj.2 ((congrFun ha1.2 j).trans hj))
        dsimp at hval; omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps2]
    have hterm2 : ∀ y ∈ Cand,
        ((Bad.filter fun a => pref a = p).filter fun a => a t = y).card ≤
          (S.card - t.val - 1).descFactorial (m - 1 - t.val) := by
      intro y hy
      have hyS : y ∈ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1
      have hyNotP : y ∉ Pset := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2
      let Rem : Finset (Fin n → ZMod 2) := S \ insert y Pset
      have hRem_card : Rem.card = S.card - t.val - 1 := by
        have hsub : insert y Pset ⊆ S := Finset.insert_subset hyS hPsub
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hyNotP, hPcard]; omega
      rw [← hRem_card, ← card_injTuple Rem (m - 1 - t.val)]
      refine Finset.card_le_card_of_injOn
        (fun a (j : Fin (m - 1 - t.val)) => a ⟨t.val + 1 + j.val, by omega⟩) ?_ ?_
      · intro a ha
        have ha1 := Finset.mem_filter.mp ha
        have ha2 := Finset.mem_filter.mp ha1.1
        have haB := Finset.mem_filter.mp ha2.1
        have ha_inj := (Finset.mem_filter.mp haB.1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun j => ?_, fun j₁ j₂ h => ?_⟩⟩
        · refine Finset.mem_sdiff.mpr ⟨ha_inj.1 _, ?_⟩
          intro hmem
          rcases Finset.mem_insert.mp hmem with heq | hP
          · have hval := congrArg Fin.val (ha_inj.2 (heq.trans ha1.2.symm))
            dsimp at hval; omega
          · rcases Finset.mem_insert.mp hP with hx' | himg
            · have hval := congrArg Fin.val (ha_inj.2 (hx'.trans haB.2.1.symm))
              dsimp at hval; omega
            · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp himg
              have hval := congrArg Fin.val
                (ha_inj.2 (hk.symm.trans (congrFun ha2.2 k).symm))
              dsimp at hval; omega
        · have hval := congrArg Fin.val (ha_inj.2 h)
          dsimp at hval; exact Fin.ext (by omega)
      · intro a₁ ha₁ a₂ ha₂ h
        have h1t := (Finset.mem_filter.mp ha₁).2
        have h2t := (Finset.mem_filter.mp ha₂).2
        have h1p := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).2
        have h2p := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).2
        have h10 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).1).2.1
        have h20 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).1).2.1
        funext idx
        rcases lt_trichotomy idx.val t.val with hlt | heq | hgt
        · rcases Nat.eq_zero_or_pos idx.val with h0 | hpos
          · have : idx = ⟨0, hm⟩ := Fin.ext h0; rw [this, h10, h20]
          · have hidx : idx = ⟨(idx.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx]
            exact (congrFun h1p ⟨idx.val - 1, by omega⟩).trans
              (congrFun h2p ⟨idx.val - 1, by omega⟩).symm
        · have : idx = t := Fin.ext heq; rw [this, h1t, h2t]
        · have hidx : idx = ⟨t.val + 1 + (idx.val - t.val - 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx]
          exact congrFun h ⟨idx.val - t.val - 1, by omega⟩
    calc ∑ y ∈ Cand, ((Bad.filter fun a => pref a = p).filter fun a => a t = y).card
        ≤ ∑ _y ∈ Cand, (S.card - t.val - 1).descFactorial (m - 1 - t.val) :=
          Finset.sum_le_sum hterm2
      _ = Cand.card * (S.card - t.val - 1).descFactorial (m - 1 - t.val) := by simp
      _ ≤ (2 ^ ℓ - t.val) * (S.card - t.val - 1).descFactorial (m - 1 - t.val) :=
          Nat.mul_le_mul_right _ hCand_card
  have herase : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hx
  calc ∑ p ∈ injTuple (S.erase x) (t.val - 1), (Bad.filter fun a => pref a = p).card
      ≤ ∑ _p ∈ injTuple (S.erase x) (t.val - 1),
          (2 ^ ℓ - t.val) * (S.card - t.val - 1).descFactorial (m - 1 - t.val) :=
        Finset.sum_le_sum hterm
    _ = (S.card - 1).descFactorial (t.val - 1) *
          ((2 ^ ℓ - t.val) * (S.card - t.val - 1).descFactorial (m - 1 - t.val)) := by
        rw [Finset.sum_const, smul_eq_mul, card_injTuple, herase]
    _ = (S.card - 1).descFactorial (t.val - 1) * (2 ^ ℓ - t.val) *
          (S.card - t.val - 1).descFactorial (m - 1 - t.val) := by ring

/-- Descending factorial splitting identity `N.descFactorial m =
N.descFactorial t * (N - t) * (N - t - 1).descFactorial (m - 1 - t)` for `t < m`. -/
private theorem descFactorial_split (N m t : ℕ) (ht : t < m) :
    N.descFactorial m =
      N.descFactorial t * (N - t) * (N - t - 1).descFactorial (m - 1 - t) := by
  have hgen : ∀ k : ℕ,
      N.descFactorial (t + 1 + k) =
        N.descFactorial t * (N - t) * (N - t - 1).descFactorial k := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero, Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one]
      ring
    | succ k ih =>
      have h1 : t + 1 + (k + 1) = (t + 1 + k) + 1 := by omega
      have h2 : N - (t + 1 + k) = N - t - 1 - k := by omega
      rw [h1, Nat.descFactorial_succ, ih, h2, Nat.descFactorial_succ]
      ring
  have h1 : m = t + 1 + (m - 1 - t) := by omega
  conv_lhs => rw [h1]
  exact hgen (m - 1 - t)

private theorem toOuterMeasure_uniformOfFinset_toReal {α : Type*}
    (A : Finset α) (hA : A.Nonempty) (E : Set α) [DecidablePred (· ∈ E)] :
    ((Cslib.Probability.PMF.uniformOfFinset A hA).toOuterMeasure E).toReal =
      ((A.filter fun x => x ∈ E).card : ℝ) / (A.card : ℝ) := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_eq_sum (s := A) (fun x hx => by
    rw [Set.indicator_apply]
    split_ifs
    · simp [Cslib.Probability.PMF.uniformOfFinset_apply, hx]
    · rfl)]
  rw [ENNReal.toReal_sum (fun x _ => by
    rw [Set.indicator_apply]
    split_ifs
    · exact PMF.apply_ne_top _ _
    · simp)]
  have hsum : ∑ x ∈ A, (E.indicator (Cslib.Probability.PMF.uniformOfFinset A hA) x).toReal =
      ∑ x ∈ A.filter (fun x => x ∈ E), (1 : ℝ) / (A.card : ℝ) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun x => x ∈ E) A)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_filter.mp hx
      rw [Set.indicator_of_mem hx'.2, Cslib.Probability.PMF.uniformOfFinset_apply]
      simp [hx'.1, one_div]
    · intro x hxA hnot
      have hxE : x ∉ E := fun h => hnot (Finset.mem_filter.mpr ⟨hxA, h⟩)
      rw [Set.indicator_of_notMem hxE, ENNReal.toReal_zero]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- **Claim 7.1 (`clm:probability-good subset`)**: for `1 ≤ d ≤ n`, `S ⊆ 𝔽_2^n` with
`\binom{ℓ}{\le d} ≤ |S|`, a uniformly random subset `T ⊆ S` of size `m = \binom{ℓ}{\le d}` has
full Hilbert dimension `h_T(d, 𝔽_2) = m` with probability at least `1 - m · 2^ℓ / |S|`. -/
theorem prob_good_subset_ge {n d ℓ : ℕ} (S : Finset (Fin n → ZMod 2))
    (hS : chooseLe ℓ d ≤ S.card) :
    let m := chooseLe ℓ d
    let P := S.powersetCard m
    have hP : P.Nonempty := by
      obtain ⟨T, hTS, hTm⟩ := Finset.exists_subset_card_eq hS
      exact ⟨T, Finset.mem_powersetCard.mpr ⟨hTS, hTm⟩⟩
    1 - (m : ℝ) * (2 : ℝ) ^ ℓ / (S.card : ℝ) ≤
      ((Cslib.Probability.PMF.uniformOfFinset P hP).toOuterMeasure
        {T | hilbertFunc (T : Set (Fin n → ZMod 2)) d = m}).toReal := by
  classical
  intro m P hP
  have hm_pos : 1 ≤ m := by
    rw [show m = chooseLe ℓ d from rfl, chooseLe_eq_sum]
    have h0 : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ d)
    calc 1 = Nat.choose ℓ 0 := (Nat.choose_zero_right ℓ).symm
      _ ≤ ∑ i ∈ Finset.range (d + 1), Nat.choose ℓ i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
  have hS_pos : 0 < S.card := lt_of_lt_of_le hm_pos hS
  by_cases hbig : S.card < 2 ^ ℓ
  · have hge1 : 1 ≤ (m : ℝ) * (2 : ℝ) ^ ℓ / (S.card : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr hS_pos)]
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      have h2 : (S.card : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast le_of_lt hbig
      nlinarith
    have hnn : 0 ≤ ((Cslib.Probability.PMF.uniformOfFinset P hP).toOuterMeasure
        {T | hilbertFunc (T : Set (Fin n → ZMod 2)) d = m}).toReal := ENNReal.toReal_nonneg
    linarith
  · push Not at hbig
    -- Convert to `Finset` card ratios.
    let GoodP := P.filter fun (T : Finset (Fin n → ZMod 2)) =>
      hilbertFunc (T : Set (Fin n → ZMod 2)) d = m
    let BadP := P.filter fun (T : Finset (Fin n → ZMod 2)) =>
      hilbertFunc (T : Set (Fin n → ZMod 2)) d ≠ m
    have hprob_eq : ((Cslib.Probability.PMF.uniformOfFinset P hP).toOuterMeasure
        {T | hilbertFunc (T : Set (Fin n → ZMod 2)) d = m}).toReal =
        (GoodP.card : ℝ) / (P.card : ℝ) := by
      rw [toOuterMeasure_uniformOfFinset_toReal]
      rfl
    rw [hprob_eq]
    have hP_card_pos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP.card_pos
    have hsplit : GoodP.card + BadP.card = P.card :=
      Finset.card_filter_add_card_filter_not (s := P)
        (p := fun (T : Finset (Fin n → ZMod 2)) => hilbertFunc (T : Set (Fin n → ZMod 2)) d = m)
    -- Bound `BadP.card * m! ≤ m * 2^ℓ * S.card.descFactorial m / S.card`.
    have hbad_nat : BadP.card * m.factorial * S.card ≤ m * 2 ^ ℓ * S.card.descFactorial m := by
      have h1 : BadP.card * m.factorial =
          ((injTuple S m).filter fun a =>
            hilbertFunc ((Finset.univ.image a : Finset _) : Set (Fin n → ZMod 2)) d ≠ m).card :=
        (card_injTuple_filter_image S m
          (fun (T : Finset (Fin n → ZMod 2)) => hilbertFunc (T : Set (Fin n → ZMod 2)) d ≠ m)).symm
      rw [h1]
      have hsub_u : ((injTuple S m).filter fun a =>
            hilbertFunc ((Finset.univ.image a : Finset _) : Set (Fin n → ZMod 2)) d ≠ m) ⊆
          (Finset.univ : Finset (Fin m)).biUnion fun t =>
            (injTuple S m).filter fun a =>
              a t ∈ degClosure d
                (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _) := by
        intro a ha
        have ha' := Finset.mem_filter.mp ha
        by_contra hnot
        apply ha'.2
        refine hilbertFunc_image_eq_of_step_avoid a fun t hmem => hnot ?_
        exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
          Finset.mem_filter.mpr ⟨ha'.1, hmem⟩⟩
      calc ((injTuple S m).filter fun a =>
              hilbertFunc ((Finset.univ.image a : Finset _) : Set (Fin n → ZMod 2)) d ≠ m).card *
              S.card
          ≤ (∑ t : Fin m, ((injTuple S m).filter fun a =>
              a t ∈ degClosure d
                (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)).card) *
              S.card :=
            Nat.mul_le_mul_right _ ((Finset.card_le_card hsub_u).trans Finset.card_biUnion_le)
        _ = ∑ t : Fin m, ((injTuple S m).filter fun a =>
              a t ∈ degClosure d
                (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)).card *
              S.card := Finset.sum_mul _ _ _
        _ ≤ ∑ _t : Fin m, 2 ^ ℓ * S.card.descFactorial m := by
            refine Finset.sum_le_sum fun t _ => ?_
            have ht_le : ((injTuple S m).filter fun a =>
                a t ∈ degClosure d
                  (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)).card ≤
                S.card.descFactorial t.val * (2 ^ ℓ - t.val) *
                  (S.card - t.val - 1).descFactorial (m - 1 - t.val) := by
              have hnc : ({a : Fin m → (Fin n → ZMod 2) |
                    a ∈ injTuple S m ∧
                    a t ∈ degClosure d
                      (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)}).ncard =
                  ((injTuple S m).filter fun a =>
                    a t ∈ degClosure d
                      (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)).card := by
                rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
                congr 1; ext a; simp
              rw [← hnc]
              exact card_badAt_le (d := d) (ℓ := ℓ) S t
            have hcross : (2 ^ ℓ - t.val) * S.card ≤ 2 ^ ℓ * (S.card - t.val) := by
              have ht_l : t.val ≤ 2 ^ ℓ := by
                have hcle : chooseLe ℓ d ≤ 2 ^ ℓ := by
                  have h1 : chooseLe ℓ d ≤ ∑ i ∈ Finset.range (ℓ + 1), Nat.choose ℓ i := by
                    rw [chooseLe_eq_sum]
                    by_cases hdℓ : d ≤ ℓ
                    · exact Finset.sum_le_sum_of_subset
                        (Finset.range_mono (Nat.succ_le_succ hdℓ))
                    · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (by omega : ℓ ≤
                      d)))]
                      intro i hi hnot
                      exact Nat.choose_eq_zero_of_lt (by
                        simp only [Finset.mem_range] at hi hnot; omega)
                  simpa [Nat.sum_range_choose] using h1
                omega
              have ht_S : t.val ≤ S.card := le_trans ht_l hbig
              zify [ht_l, ht_S]
              nlinarith
            calc ((injTuple S m).filter fun a =>
                    a t ∈ degClosure d
                      (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)).card *
                    S.card
                ≤ (S.card.descFactorial t.val * (2 ^ ℓ - t.val) *
                    (S.card - t.val - 1).descFactorial (m - 1 - t.val)) * S.card :=
                  Nat.mul_le_mul_right _ ht_le
              _ = S.card.descFactorial t.val * ((2 ^ ℓ - t.val) * S.card) *
                    (S.card - t.val - 1).descFactorial (m - 1 - t.val) := by ring
              _ ≤ S.card.descFactorial t.val * (2 ^ ℓ * (S.card - t.val)) *
                    (S.card - t.val - 1).descFactorial (m - 1 - t.val) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcross)
              _ = 2 ^ ℓ * (S.card.descFactorial t.val * (S.card - t.val) *
                    (S.card - t.val - 1).descFactorial (m - 1 - t.val)) := by ring
              _ = 2 ^ ℓ * S.card.descFactorial m := by
                  rw [← descFactorial_split S.card m t.val t.isLt]
        _ = m * 2 ^ ℓ * S.card.descFactorial m := by simp [mul_assoc]
    have hdesc_eq : S.card.descFactorial m = P.card * m.factorial := by
      have : P.card = Nat.choose S.card m := Finset.card_powersetCard m S
      rw [this, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    rw [hdesc_eq] at hbad_nat
    have hbad_div : (BadP.card : ℝ) / (P.card : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ ℓ / (S.card : ℝ) := by
      have hfac_pos : 0 < m.factorial := Nat.factorial_pos m
      have hnat' : BadP.card * S.card ≤ m * 2 ^ ℓ * P.card := by
        refine Nat.le_of_mul_le_mul_right ?_ hfac_pos
        calc BadP.card * S.card * m.factorial
            = BadP.card * m.factorial * S.card := by ring
          _ ≤ m * 2 ^ ℓ * (P.card * m.factorial) := hbad_nat
          _ = m * 2 ^ ℓ * P.card * m.factorial := by ring
      have hr : (BadP.card : ℝ) * (S.card : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ ℓ * (P.card : ℝ) := by
        exact_mod_cast hnat'
      rw [div_le_div_iff₀ hP_card_pos (Nat.cast_pos.mpr hS_pos)]
      exact hr
    have hgood_eq : (GoodP.card : ℝ) / (P.card : ℝ) = 1 - (BadP.card : ℝ) / (P.card : ℝ) := by
      have hcast : (GoodP.card : ℝ) + (BadP.card : ℝ) = (P.card : ℝ) := by exact_mod_cast hsplit
      rw [eq_sub_iff_add_eq, ← add_div, hcast, div_self hP_card_pos.ne']
    rw [hgood_eq]
    linarith

/-- **Lemma 7.2 (`clm:probability-x-in-good-subset`)**: for `S ⊆ 𝔽_2^n` with `m = \binom{ℓ}{\le d}`
and `δ = m · 2^ℓ / |S| < 1`, letting `G` be the subsets `T ⊆ S` of size `m` with full Hilbert
dimension `h_T(d, 𝔽_2) = m`, every `x ∈ S` satisfies
`(1 - δ) m / |S| ≤ Pr_{T ∈_u G}[x ∈ T] ≤ (1 - δ)⁻¹ m / |S|`. -/
theorem prob_mem_good_subset_bounds {n d ℓ : ℕ} (S : Finset (Fin n → ZMod 2))
    (hδ_lt : (chooseLe ℓ d : ℝ) * (2 : ℝ) ^ ℓ / (S.card : ℝ) < 1)
    (hS_ne : S.Nonempty) :
    let m := chooseLe ℓ d
    let δ : ℝ := (m : ℝ) * (2 : ℝ) ^ ℓ / (S.card : ℝ)
    let G := (S.powersetCard m).filter fun (T : Finset (Fin n → ZMod 2)) =>
      hilbertFunc (T : Set (Fin n → ZMod 2)) d = m
    ∃ hG : G.Nonempty, ∀ x ∈ S,
      (1 - δ) * ((m : ℝ) / (S.card : ℝ)) ≤
        ((Cslib.Probability.PMF.uniformOfFinset G hG).toOuterMeasure {T | x ∈ T}).toReal ∧
      ((Cslib.Probability.PMF.uniformOfFinset G hG).toOuterMeasure {T | x ∈ T}).toReal ≤
        (1 - δ)⁻¹ * ((m : ℝ) / (S.card : ℝ)) := by
  classical
  intro m δ G
  have hm_pos : 1 ≤ m := by
    rw [show m = chooseLe ℓ d from rfl, chooseLe_eq_sum]
    have h0 : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ d)
    calc 1 = Nat.choose ℓ 0 := (Nat.choose_zero_right ℓ).symm
      _ ≤ ∑ i ∈ Finset.range (d + 1), Nat.choose ℓ i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
  have hS_pos : 0 < S.card := hS_ne.card_pos
  have hS_rpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_pos
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hS_ge_pow : 2 ^ ℓ ≤ S.card := by
    have h1 : (m : ℝ) * (2 : ℝ) ^ ℓ < (S.card : ℝ) := (div_lt_one hS_rpos).mp hδ_lt
    have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    have h3 : (2 : ℝ) ^ ℓ < (S.card : ℝ) := by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ ℓ by positivity]
    exact Nat.le_of_lt (by exact_mod_cast h3)
  have hm_le_pow : m ≤ 2 ^ ℓ := by
    have h1 : chooseLe ℓ d ≤ ∑ i ∈ Finset.range (ℓ + 1), Nat.choose ℓ i := by
      rw [chooseLe_eq_sum]
      by_cases hdℓ : d ≤ ℓ
      · exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hdℓ))
      · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (by omega : ℓ ≤ d)))]
        intro i hi hnot
        exact Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range] at hi hnot; omega)
    simpa [Nat.sum_range_choose] using h1
  have hm_le_S : m ≤ S.card := hm_le_pow.trans hS_ge_pow
  let P := S.powersetCard m
  have hP : P.Nonempty := by
    obtain ⟨T, hTS, hTm⟩ := Finset.exists_subset_card_eq hm_le_S
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨hTS, hTm⟩⟩
  have hprobG := prob_good_subset_ge (d := d) (ℓ := ℓ) S hm_le_S
  dsimp only at hprobG
  have hprobG_eq : ((Cslib.Probability.PMF.uniformOfFinset P hP).toOuterMeasure
      {T | hilbertFunc (T : Set (Fin n → ZMod 2)) d = m}).toReal = (G.card : ℝ) / (P.card : ℝ) := by
    rw [toOuterMeasure_uniformOfFinset_toReal]
    rfl
  rw [hprobG_eq] at hprobG
  have h1mδ : 0 < 1 - δ := by linarith
  have hP_pos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP.card_pos
  have hG_rpos : 0 < (G.card : ℝ) := by
    have : 0 < (G.card : ℝ) / (P.card : ℝ) := lt_of_lt_of_le h1mδ hprobG
    exact (div_pos_iff_of_pos_right hP_pos).mp this
  have hG_ne : G.Nonempty := Finset.card_pos.mp (by exact_mod_cast hG_rpos)
  refine ⟨hG_ne, fun x hx => ?_⟩
  let Px := P.filter fun T => x ∈ T
  let Gx := G.filter fun T => x ∈ T
  let BadPx := P.filter fun (T : Finset (Fin n → ZMod 2)) =>
    x ∈ T ∧ hilbertFunc (T : Set (Fin n → ZMod 2)) d ≠ m
  have hPx_card : Px.card * S.card = P.card * m := by
    have hPx_eq : Px.card = Nat.choose (S.card - 1) (m - 1) := by
      have hbij : Px.card = ((S.erase x).powersetCard (m - 1)).card := by
        refine Finset.card_bij (fun T _ => T.erase x) ?_ ?_ ?_
        · intro T hT
          have hT' := Finset.mem_filter.mp hT
          have hTP := Finset.mem_powersetCard.mp hT'.1
          refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase x hTP.1, ?_⟩
          rw [Finset.card_erase_of_mem hT'.2, hTP.2]
        · intro T₁ hT₁ T₂ hT₂ heq
          have hx1 := (Finset.mem_filter.mp hT₁).2
          have hx2 := (Finset.mem_filter.mp hT₂).2
          rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, heq]
        · intro U hU
          have hUP := Finset.mem_powersetCard.mp hU
          have hxU : x ∉ U := fun h => (Finset.mem_erase.mp (hUP.1 h)).1 rfl
          refine ⟨insert x U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
            Finset.mem_insert_self x U⟩, Finset.erase_insert hxU⟩
          · exact Finset.insert_subset hx (hUP.1.trans (Finset.erase_subset x S))
          · rw [Finset.card_insert_of_notMem hxU, hUP.2]; omega
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hx]
    rw [hPx_eq, Finset.card_powersetCard]
    have hS1 : S.card = (S.card - 1) + 1 := by omega
    have hm1 : m = (m - 1) + 1 := by omega
    have hstep := Nat.add_one_mul_choose_eq (S.card - 1) (m - 1)
    rw [← hS1, ← hm1] at hstep
    linarith
  have hGx_prob_eq :
      ((Cslib.Probability.PMF.uniformOfFinset G hG_ne).toOuterMeasure {T | x ∈ T}).toReal =
        (Gx.card : ℝ) / (G.card : ℝ) := by
    rw [toOuterMeasure_uniformOfFinset_toReal]
    rfl
  rw [hGx_prob_eq]
  have hPx_ratio : (Px.card : ℝ) / (P.card : ℝ) = (m : ℝ) / (S.card : ℝ) := by
    rw [div_eq_div_iff hP_pos.ne' hS_rpos.ne']
    exact_mod_cast (hPx_card.trans (mul_comm _ _))
  have hGx_add_BadPx : Gx.card + BadPx.card = Px.card := by
    have h1 : Gx = Px.filter fun (T : Finset (Fin n → ZMod 2)) =>
        hilbertFunc (T : Set (Fin n → ZMod 2)) d = m := by
      ext T; simp only [Gx, G, Px, Finset.mem_filter]; tauto
    have h2 : BadPx = Px.filter fun (T : Finset (Fin n → ZMod 2)) =>
        hilbertFunc (T : Set (Fin n → ZMod 2)) d ≠ m := by
      ext T; simp only [BadPx, Px, Finset.mem_filter]; tauto
    rw [h1, h2]
    exact Finset.card_filter_add_card_filter_not (s := Px)
      (p := fun (T : Finset (Fin n → ZMod 2)) => hilbertFunc (T : Set (Fin n → ZMod 2)) d = m)
  constructor
  · -- Lower bound: `Gx.card / G.card ≥ Gx.card / P.card ≥ (1 - δ) * (m / S.card)`.
    have hbadx_nat : BadPx.card * (m - 1).factorial * S.card ≤
        m * 2 ^ ℓ * (S.card - 1).descFactorial (m - 1) := by
      have h1 : BadPx.card * (m - 1).factorial =
          ((injTuple S m).filter fun a =>
            a ⟨0, hm_pos⟩ = x ∧
            hilbertFunc ((Finset.univ.image a : Finset _) : Set (Fin n → ZMod 2)) d ≠ m).card :=
        (card_injTuple_zero_eq_filter_image S hm_pos x
          (fun (T : Finset (Fin n → ZMod 2)) => hilbertFunc (T : Set (Fin n → ZMod 2)) d ≠ m)).symm
      rw [h1]
      have hsub_u : ((injTuple S m).filter fun a =>
            a ⟨0, hm_pos⟩ = x ∧
            hilbertFunc ((Finset.univ.image a : Finset _) : Set (Fin n → ZMod 2)) d ≠ m) ⊆
          (Finset.univ.filter fun t : Fin m => 1 ≤ t.val).biUnion fun t =>
            (injTuple S m).filter fun a =>
              a ⟨0, hm_pos⟩ = x ∧
              a t ∈ degClosure d
                (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _) := by
        intro a ha
        have ha' := Finset.mem_filter.mp ha
        by_contra hnot
        apply ha'.2.2
        refine hilbertFunc_image_eq_of_step_avoid a fun t hmem => ?_
        rcases Nat.eq_zero_or_pos t.val with ht0 | htpos
        · have hemp : (Finset.univ.filter fun s : Fin m => s < t).image a = ∅ := by
            ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]
            rintro ⟨s, hs, _⟩
            have : s.val < t.val := hs
            omega
          rw [hemp, Finset.coe_empty, degClosure_empty] at hmem
          exact hmem
        · exact hnot (Finset.mem_biUnion.mpr ⟨t,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, htpos⟩,
            Finset.mem_filter.mpr ⟨ha'.1, ha'.2.1, hmem⟩⟩)
      calc ((injTuple S m).filter fun a => a ⟨0, hm_pos⟩ = x ∧
              hilbertFunc ((Finset.univ.image a : Finset _) : Set (Fin n → ZMod 2)) d ≠ m).card *
              S.card
          ≤ (∑ t ∈ Finset.univ.filter (fun t : Fin m => 1 ≤ t.val),
              ((injTuple S m).filter fun a => a ⟨0, hm_pos⟩ = x ∧
                a t ∈ degClosure d
                  (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)).card) *
              S.card :=
            Nat.mul_le_mul_right _ ((Finset.card_le_card hsub_u).trans Finset.card_biUnion_le)
        _ = ∑ t ∈ Finset.univ.filter (fun t : Fin m => 1 ≤ t.val),
              ((injTuple S m).filter fun a => a ⟨0, hm_pos⟩ = x ∧
                a t ∈ degClosure d
                  (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)).card *
              S.card := Finset.sum_mul _ _ _
        _ ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin m => 1 ≤ t.val),
              2 ^ ℓ * (S.card - 1).descFactorial (m - 1) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht1 : 1 ≤ t.val := (Finset.mem_filter.mp ht).2
            have ht_le : ((injTuple S m).filter fun a => a ⟨0, hm_pos⟩ = x ∧
                a t ∈ degClosure d
                  (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)).card ≤
                (S.card - 1).descFactorial (t.val - 1) * (2 ^ ℓ - t.val) *
                  (S.card - t.val - 1).descFactorial (m - 1 - t.val) := by
              have hnc : ({a : Fin m → (Fin n → ZMod 2) |
                    a ∈ injTuple S m ∧ a ⟨0, hm_pos⟩ = x ∧
                    a t ∈ degClosure d
                      (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)}).ncard =
                  ((injTuple S m).filter fun a => a ⟨0, hm_pos⟩ = x ∧
                    a t ∈ degClosure d
                      (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)).card := by
                rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
                congr 1; ext a; simp
              rw [← hnc]
              exact card_badAt_given_zero_le (d := d) (ℓ := ℓ) S hx hm_pos t ht1
            have hcross : (2 ^ ℓ - t.val) * S.card ≤ 2 ^ ℓ * (S.card - t.val) := by
              have ht_l : t.val ≤ 2 ^ ℓ := le_trans (le_of_lt t.isLt) hm_le_pow
              have ht_S : t.val ≤ S.card := le_trans ht_l hS_ge_pow
              zify [ht_l, ht_S]
              nlinarith
            have hsplit_d : (S.card - 1).descFactorial (m - 1) =
                (S.card - 1).descFactorial (t.val - 1) * (S.card - t.val) *
                  (S.card - t.val - 1).descFactorial (m - 1 - t.val) := by
              have h := descFactorial_split (S.card - 1) (m - 1) (t.val - 1) (by omega)
              have h1 : S.card - 1 - (t.val - 1) = S.card - t.val := by omega
              have h3 : m - 1 - 1 - (t.val - 1) = m - 1 - t.val := by omega
              rwa [h1, h3] at h
            calc ((injTuple S m).filter fun a => a ⟨0, hm_pos⟩ = x ∧
                    a t ∈ degClosure d
                      (((Finset.univ.filter fun s => s < t).image a : Finset _) : Set _)).card *
                    S.card
                ≤ ((S.card - 1).descFactorial (t.val - 1) * (2 ^ ℓ - t.val) *
                    (S.card - t.val - 1).descFactorial (m - 1 - t.val)) * S.card :=
                  Nat.mul_le_mul_right _ ht_le
              _ = (S.card - 1).descFactorial (t.val - 1) * ((2 ^ ℓ - t.val) * S.card) *
                    (S.card - t.val - 1).descFactorial (m - 1 - t.val) := by ring
              _ ≤ (S.card - 1).descFactorial (t.val - 1) * (2 ^ ℓ * (S.card - t.val)) *
                    (S.card - t.val - 1).descFactorial (m - 1 - t.val) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcross)
              _ = 2 ^ ℓ * ((S.card - 1).descFactorial (t.val - 1) * (S.card - t.val) *
                    (S.card - t.val - 1).descFactorial (m - 1 - t.val)) := by ring
              _ = 2 ^ ℓ * (S.card - 1).descFactorial (m - 1) := by rw [← hsplit_d]
        _ ≤ m * 2 ^ ℓ * (S.card - 1).descFactorial (m - 1) := by
            rw [Finset.sum_const, smul_eq_mul, ← mul_assoc]
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
            exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    have hdesc_px : (S.card - 1).descFactorial (m - 1) = Px.card * (m - 1).factorial := by
      have h1 : Px.card * S.card = Nat.choose S.card m * m := by
        simpa [P, Finset.card_powersetCard] using hPx_card
      have h2 : Nat.choose (S.card - 1) (m - 1) * S.card = Nat.choose S.card m * m := by
        have hS1 : S.card = (S.card - 1) + 1 := by omega
        have hm1 : m = (m - 1) + 1 := by omega
        have hstep := Nat.add_one_mul_choose_eq (S.card - 1) (m - 1)
        rw [← hS1, ← hm1] at hstep
        linarith
      have hPx_eq : Px.card = Nat.choose (S.card - 1) (m - 1) :=
        Nat.eq_of_mul_eq_mul_right hS_pos (h1.trans h2.symm)
      rw [hPx_eq, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    rw [hdesc_px] at hbadx_nat
    have hPx_pos : (0 : ℝ) < Px.card := by
      have : 0 < Px.card * S.card := by
        rw [hPx_card]; exact Nat.mul_pos hP.card_pos hm_pos
      exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right this)
    have hbadx_ratio : (BadPx.card : ℝ) / (Px.card : ℝ) ≤ δ := by
      have hfac_pos : 0 < (m - 1).factorial := Nat.factorial_pos (m - 1)
      have hnat' : BadPx.card * S.card ≤ m * 2 ^ ℓ * Px.card := by
        refine Nat.le_of_mul_le_mul_right ?_ hfac_pos
        calc BadPx.card * S.card * (m - 1).factorial
            = BadPx.card * (m - 1).factorial * S.card := by ring
          _ ≤ m * 2 ^ ℓ * (Px.card * (m - 1).factorial) := hbadx_nat
          _ = m * 2 ^ ℓ * Px.card * (m - 1).factorial := by ring
      rw [div_le_div_iff₀ hPx_pos hS_rpos]
      exact_mod_cast hnat'
    have hGx_ge : (1 - δ) * (Px.card : ℝ) ≤ (Gx.card : ℝ) := by
      have hcast : (Gx.card : ℝ) + (BadPx.card : ℝ) = (Px.card : ℝ) := by
        exact_mod_cast hGx_add_BadPx
      have hbd : (BadPx.card : ℝ) ≤ δ * (Px.card : ℝ) := (div_le_iff₀ hPx_pos).mp hbadx_ratio
      linarith
    have hG_le_P : (G.card : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le P _
    calc (1 - δ) * ((m : ℝ) / (S.card : ℝ))
        = (1 - δ) * ((Px.card : ℝ) / (P.card : ℝ)) := by rw [hPx_ratio]
      _ = ((1 - δ) * (Px.card : ℝ)) / (P.card : ℝ) := by ring
      _ ≤ (Gx.card : ℝ) / (P.card : ℝ) := by gcongr
      _ ≤ (Gx.card : ℝ) / (G.card : ℝ) := by gcongr
  · -- Upper bound: `Gx.card / G.card ≤ Px.card / G.card = (Px.card / P.card) / (G.card / P.card)`.
    have hGx_le_Px : (Gx.card : ℝ) ≤ (Px.card : ℝ) := by
      have : Gx.card ≤ Px.card := by omega
      exact_mod_cast this
    calc (Gx.card : ℝ) / (G.card : ℝ)
        ≤ (Px.card : ℝ) / (G.card : ℝ) := by gcongr
      _ = ((Px.card : ℝ) / (P.card : ℝ)) / ((G.card : ℝ) / (P.card : ℝ)) := by
          field_simp [hP_pos.ne', hG_rpos.ne']
      _ = ((m : ℝ) / (S.card : ℝ)) / ((G.card : ℝ) / (P.card : ℝ)) := by rw [hPx_ratio]
      _ ≤ ((m : ℝ) / (S.card : ℝ)) / (1 - δ) := by gcongr
      _ = (1 - δ)⁻¹ * ((m : ℝ) / (S.card : ℝ)) := by rw [div_eq_inv_mul]

end FullHilbertDimension

end Papers.arxiv_2405_10277
