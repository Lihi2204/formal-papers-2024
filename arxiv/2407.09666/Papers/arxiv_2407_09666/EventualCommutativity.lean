module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Berele, Peter Danchev, Bridget Eileen
   Tenner, "Two-Term Polynomial Identities", arXiv:2407.09666, https://arxiv.org/abs/2407.09666.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09666.BlockSubgroups

import Mathlib.GroupTheory.Perm.Closure

/-!
# Eventual Commutativity Bounds and Sharpness

Formalization of the second half of Section 2.2 (`main.tex:356-423`) of Berele, Danchev, and
Tenner, "Two-Term Polynomial Identities" (`arXiv:2407.09666`), under standard Lean axioms:

1. **Lemma `lem:S44` (`main.tex:357-375`)**: `S(n + 2; 4, 4) ≤ H_{n + 2}` for all `0 < n`.
2. **Theorem `thm:main` (`main.tex:379-389`, repaired at `n = 4, σ = (13)(24)`)**: eventual
   commutativity of degree `3` (`n = 2`), `4` (`n = 3`), `5` (`n = 4, σ ≠ (13)(24)`), `6`
   (`n = 4, σ = (13)(24)`), and `2n - 3` (`n ≥ 5`).
3. **Sharpness (`main.tex:393-423`)**: invariance of `S(n; a, a)` under `permStep` when
   `2 * a + 1 ≤ n`, and sharpness of `2n - 3` at `σ = (12)(n-1, n)` for `n ≥ 4`.
-/

public section

namespace Papers.arxiv_2407_09666

open Equiv (Perm swap)
open NonUnitalFreeAlgebra (permWord permWord_def)
open FreeSemigroup (lift ofFin lift_ofFin_succ)

/-! ### 1. Lemma `lem:S44` and Theorem `thm:main` (repaired) -/

section LemS44AndMain

variable {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

private lemma lift_ofFin_comp_succ {k : ℕ} (hk : 0 < k) (f : Fin (k + 1) → A) :
    lift f (ofFin hk (⇑(1 : Perm (Fin (k + 1))) ∘ Fin.succ)) =
      lift (f ∘ Fin.succ) (permWord hk 1) := by
  rw [permWord_def]
  have hm : ofFin hk (⇑(1 : Perm (Fin (k + 1))) ∘ Fin.succ) =
      FreeSemigroup.map Fin.succ (ofFin hk (⇑(1 : Perm (Fin k)))) := by
    rw [FreeSemigroup.map_ofFin]; rfl
  rw [hm]
  exact DFunLike.congr_fun
    (FreeSemigroup.hom_ext (funext fun x ↦ by simp) :
      (lift f).comp (FreeSemigroup.map Fin.succ) = lift (f ∘ Fin.succ)) _

private lemma lift_permWord_eq_of_fun' {k : ℕ} (hk : 0 < k) (v : Fin k → A)
    (σ : Perm (Fin k)) :
    lift v (permWord hk σ) = lift (v ∘ σ) (permWord hk 1) := by
  rw [permWord_def, permWord_def]
  have h : ofFin hk (⇑σ) = FreeSemigroup.map (⇑σ) (ofFin hk (⇑(1 : Perm (Fin k)))) := by
    rw [FreeSemigroup.map_ofFin]; rfl
  rw [h]
  exact DFunLike.congr_fun
    (FreeSemigroup.hom_ext (funext fun x ↦ by simp) :
      (lift v).comp (FreeSemigroup.map (⇑σ)) = lift (v ∘ σ)) _

private lemma lift_update_second_of_swap01 {n : ℕ} (hn3 : 3 ≤ n) {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A (by omega : 0 < n) σ)
    (h0 : σ ⟨0, by omega⟩ = ⟨1, by omega⟩) (h1 : σ ⟨1, by omega⟩ = ⟨0, by omega⟩) :
    Fin.cycleIcc ⟨1, by omega⟩ ⟨(σ ⟨2, by omega⟩).1, by omega⟩ ∈
      permSubgroup F A (by omega : 0 < n + 1) := by
  have hn : 0 < n := by omega
  let i₀ : Fin n := σ ⟨2, by omega⟩
  have hi₀_ge : 2 ≤ i₀.1 := by
    by_contra h
    rcases (by omega : i₀.1 = 0 ∨ i₀.1 = 1) with h0' | h1'
    · have := σ.injective ((Fin.ext h0' : i₀ = ⟨0, hn⟩).trans h1.symm)
      simp [Fin.ext_iff] at this
    · have := σ.injective ((Fin.ext h1' : i₀ = ⟨1, by omega⟩).trans h0.symm)
      simp [Fin.ext_iff] at this
  have hmul : ∀ (z : A) (x : Fin n → A),
      lift (Function.update x ⟨0, hn⟩ (x ⟨0, hn⟩ * z)) (permWord hn 1) =
        lift (Function.update x i₀ (z * x i₀)) (permWord hn 1) := by
    intro z x
    have hA1 := (satisfiesPermId_iff_eval_eq hn σ).mp hσ
      (Function.update x ⟨0, hn⟩ (x ⟨0, hn⟩ * z))
    have hA2 := (satisfiesPermId_iff_eval_eq hn σ).mp hσ
      (Function.update x i₀ (z * x i₀))
    rw [hA1, hA2]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [permWord_def,
      lift_ofFin_succ _ (by omega : 0 < m + 2), lift_ofFin_succ _ (by omega : 0 < m + 2),
      lift_ofFin_succ _ (by omega : 0 < m + 1), lift_ofFin_succ _ (by omega : 0 < m + 1)]
    have h0' : σ ⟨0, by omega⟩ = ⟨1, by omega⟩ := h0
    have h1' : σ ⟨1, by omega⟩ = ⟨0, by omega⟩ := h1
    have h2' : σ ⟨2, by omega⟩ = i₀ := rfl
    have hne10 : (⟨1, by omega⟩ : Fin (m + 3)) ≠ ⟨0, by omega⟩ := by simp
    have hne1i : (⟨1, by omega⟩ : Fin (m + 3)) ≠ i₀ := by simp [Fin.ext_iff]; omega
    have hne0i : (⟨0, by omega⟩ : Fin (m + 3)) ≠ i₀ := by simp [Fin.ext_iff]; omega
    have hu1 : Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ * z) (σ 0) = x ⟨1, by omega⟩ := by
      change Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ * z) (σ ⟨0, by omega⟩) = _
      rw [h0', Function.update_of_ne hne10]
    have hu2 : Function.update x i₀ (z * x i₀) (σ 0) = x ⟨1, by omega⟩ := by
      change Function.update x i₀ (z * x i₀) (σ ⟨0, by omega⟩) = _
      rw [h0', Function.update_of_ne hne1i]
    have hu3 : Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ * z) (σ 1) =
        x ⟨0, by omega⟩ * z := by
      have h1eq : (1 : Fin (m + 3)) = ⟨1, by omega⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt])
      rw [h1eq, h1', Function.update_self]
    have hu4 : Function.update x i₀ (z * x i₀) (σ 1) = x ⟨0, by omega⟩ := by
      have h1eq : (1 : Fin (m + 3)) = ⟨1, by omega⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt])
      rw [h1eq, h1', Function.update_of_ne hne0i]
    have hu5 : Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ * z) (σ 2) = x i₀ := by
      have h2eq : (2 : Fin (m + 3)) = ⟨2, by omega⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt])
      rw [h2eq, h2', Function.update_of_ne hne0i.symm]
    have hu6 : Function.update x i₀ (z * x i₀) (σ 2) = z * x i₀ := by
      have h2eq : (2 : Fin (m + 3)) = ⟨2, by omega⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt])
      rw [h2eq, h2', Function.update_self]
    have htail : ∀ k : Fin m,
        Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ * z) (σ k.succ.succ.succ) =
        Function.update x i₀ (z * x i₀) (σ k.succ.succ.succ) := fun k ↦ by
      have hne0 : σ k.succ.succ.succ ≠ ⟨0, by omega⟩ := fun h ↦ by
        have hv := congrArg Fin.val (σ.injective (h.trans h1'.symm)); simp at hv
      have hnei : σ k.succ.succ.succ ≠ i₀ := fun h ↦ by
        have hv := congrArg Fin.val (σ.injective (h.trans h2'.symm)); simp at hv
      rw [Function.update_of_ne hne0, Function.update_of_ne hnei]
    rcases m with _ | m'
    · simp only [FreeSemigroup.ofFin_one, FreeSemigroup.lift_of, Function.comp_apply]
      change Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ * z) (σ 0) *
          (Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ * z) (σ 1) *
            Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ * z) (σ 2)) =
        Function.update x i₀ (z * x i₀) (σ 0) *
          (Function.update x i₀ (z * x i₀) (σ 1) *
            Function.update x i₀ (z * x i₀) (σ 2))
      rw [hu1, hu2, hu3, hu4, hu5, hu6, mul_assoc]
    · rw [lift_ofFin_succ _ (Nat.succ_pos m'), lift_ofFin_succ _ (Nat.succ_pos m')]
      have hcomp : ∀ (w : Fin (m' + 4) → A),
          lift w (ofFin (Nat.succ_pos m') ((⇑σ ∘ Fin.succ ∘ Fin.succ) ∘ Fin.succ)) =
            lift (fun k : Fin (m' + 1) ↦ w (σ k.succ.succ.succ))
              (ofFin (Nat.succ_pos m') (⇑(1 : Perm (Fin (m' + 1))))) := fun w ↦ by
        have hm : ofFin (Nat.succ_pos m') ((⇑σ ∘ Fin.succ ∘ Fin.succ) ∘ Fin.succ) =
            FreeSemigroup.map (fun k : Fin (m' + 1) ↦ σ k.succ.succ.succ)
              (ofFin (Nat.succ_pos m') (⇑(1 : Perm (Fin (m' + 1))))) := by
          rw [FreeSemigroup.map_ofFin]; rfl
        rw [hm]
        exact DFunLike.congr_fun
          (FreeSemigroup.hom_ext (funext fun k ↦ by simp) :
            (lift w).comp (FreeSemigroup.map _) = lift _) _
      have hrest : lift (Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ * z))
          (ofFin (Nat.succ_pos m') ((⇑σ ∘ Fin.succ ∘ Fin.succ) ∘ Fin.succ)) =
          lift (Function.update x i₀ (z * x i₀))
            (ofFin (Nat.succ_pos m') ((⇑σ ∘ Fin.succ ∘ Fin.succ) ∘ Fin.succ)) := by
        rw [hcomp, hcomp]
        exact congrArg (fun g ↦ lift g _) (funext htail)
      change Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ * z) (σ 0) *
          (Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ * z) (σ 1) *
            (Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ * z) (σ 2) *
              lift (Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ * z))
                (ofFin (Nat.succ_pos m') ((⇑σ ∘ Fin.succ ∘ Fin.succ) ∘ Fin.succ)))) =
        Function.update x i₀ (z * x i₀) (σ 0) *
          (Function.update x i₀ (z * x i₀) (σ 1) *
            (Function.update x i₀ (z * x i₀) (σ 2) *
              lift (Function.update x i₀ (z * x i₀))
                (ofFin (Nat.succ_pos m') ((⇑σ ∘ Fin.succ ∘ Fin.succ) ∘ Fin.succ))))
      rw [hu1, hu2, hu3, hu4, hu5, hu6, hrest]; simp only [mul_assoc]
  rw [mem_permSubgroup_iff, satisfiesPermId_iff_eval_eq]
  intro v
  let g : Fin n → A :=
    Fin.cons (v 0) (fun t : Fin (n - 1) ↦ v ⟨t.1 + 2, by omega⟩) ∘
      finCongr (by omega : n = (n - 1) + 1)
  have hv := hmul (v 1) g
  have hlhs : lift (Function.update g ⟨0, hn⟩ (g ⟨0, hn⟩ * v 1)) (permWord hn 1) =
      lift v (permWord (Nat.succ_pos n) 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [permWord_def, permWord_def, lift_ofFin_succ _ (by omega : 0 < m + 1),
      lift_ofFin_succ _ (by omega : 0 < m + 2), lift_ofFin_comp_succ (by omega : 0 < m + 1),
      lift_ofFin_comp_succ (by omega : 0 < m + 2)]
    nth_rw 2 [permWord_def]
    rw [lift_ofFin_succ _ (by omega : 0 < m + 1), lift_ofFin_comp_succ (by omega : 0 < m + 1)]
    simp only [Equiv.Perm.one_apply, Function.comp_apply]
    have hg0 : g 0 = v 0 := by simp [g]
    have hup0 : Function.update g ⟨0, hn⟩ (g ⟨0, hn⟩ * v 1) 0 = v 0 * v 1 := by
      change Function.update g 0 (g 0 * v 1) 0 = v 0 * v 1
      rw [Function.update_self, hg0]
    rw [hup0, mul_assoc]
    congr 1
  have hrhs : lift (Function.update g i₀ (v 1 * g i₀)) (permWord hn 1) =
      lift v (permWord (Nat.succ_pos n) (Fin.cycleIcc ⟨1, by omega⟩ ⟨i₀.1, by omega⟩)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [permWord_def, permWord_def, lift_ofFin_succ _ (by omega : 0 < m + 1),
      lift_ofFin_succ _ (by omega : 0 < m + 2)]
    simp only [Equiv.Perm.one_apply]
    have hc0 : Fin.cycleIcc (⟨1, by omega⟩ : Fin (m + 3)) ⟨i₀.1, by omega⟩ 0 = 0 :=
      Fin.cycleIcc_of_lt (show (0 : Fin (m + 3)).1 < 1 by simp)
    rw [hc0]
    have hne0 : (0 : Fin (m + 2)) ≠ i₀ := by simp [Fin.ext_iff]; omega
    rw [Function.update_of_ne hne0]
    have hg0 : g 0 = v 0 := by simp [g]
    rw [hg0]
    congr 1
    rw [lift_ofFin_comp_succ (by omega : 0 < m + 1)]
    let w : Fin (m + 2) → A := v ∘ Fin.succ
    have hcr := lift_update_cycleRange (by omega : 0 < m + 1)
      (⟨i₀.1 - 1, by omega⟩ : Fin (m + 1)) (by simp [Fin.ext_iff]; omega) w
    have hL' : Function.update g i₀ (v 1 * g i₀) ∘ Fin.succ =
        Function.update (w ∘ Fin.succ) ⟨i₀.1 - 1, by omega⟩
          (w 0 * w (⟨i₀.1 - 1, by omega⟩ : Fin (m + 1)).succ) := by
      ext t
      by_cases ht : t.1 = i₀.1 - 1
      · have h1 : t.succ = i₀ := Fin.ext (by simp; omega)
        have h2 : t = ⟨i₀.1 - 1, by omega⟩ := Fin.ext ht
        rw [Function.comp_apply, h1, h2, Function.update_self, Function.update_self]
        have hi' : finCongr (by omega : m + 2 = (m + 2 - 1) + 1) i₀ =
            (⟨i₀.1 - 1, by omega⟩ : Fin (m + 2 - 1)).succ := Fin.ext (by simp; omega)
        simp only [g, Function.comp_apply, hi', Fin.cons_succ, w]
        rfl
      · have h1 : t.succ ≠ i₀ := fun h ↦ ht (by have := congrArg Fin.val h; simp at this; omega)
        have h2 : t ≠ ⟨i₀.1 - 1, by omega⟩ := fun h ↦ ht (congrArg Fin.val h)
        rw [Function.comp_apply, Function.update_of_ne h1, Function.update_of_ne h2]
        have ht' : finCongr (by omega : m + 2 = (m + 2 - 1) + 1) t.succ =
            (⟨t.1, by omega⟩ : Fin (m + 2 - 1)).succ := Fin.ext (by simp)
        simp only [g, Function.comp_apply, ht', Fin.cons_succ, w]
        exact congrArg v (Fin.ext (by simp))
    have hR' : lift w (permWord (by omega : 0 < m + 2)
          (Fin.cycleRange ⟨(⟨i₀.1 - 1, by omega⟩ : Fin (m + 1)).1, by omega⟩)) =
        lift v (ofFin (by omega : 0 < m + 2)
          (⇑(Fin.cycleIcc (⟨1, by omega⟩ : Fin (m + 3)) ⟨i₀.1, by omega⟩) ∘ Fin.succ)) := by
      rw [lift_permWord_eq_of_fun', permWord_def]
      let φ : Fin (m + 2) → Fin (m + 3) :=
        ⇑(Fin.cycleIcc (⟨1, by omega⟩ : Fin (m + 3)) ⟨i₀.1, by omega⟩) ∘ Fin.succ
      have hmap : ofFin (by omega : 0 < m + 2) φ =
          FreeSemigroup.map φ (ofFin (by omega : 0 < m + 2) (⇑(1 : Perm (Fin (m + 2))))) := by
        rw [FreeSemigroup.map_ofFin]; rfl
      change _ = lift v (ofFin (by omega : 0 < m + 2) φ)
      rw [hmap]
      have hcomp : lift v (FreeSemigroup.map φ
          (ofFin (by omega : 0 < m + 2) (⇑(1 : Perm (Fin (m + 2)))))) =
          lift (v ∘ φ) (ofFin (by omega : 0 < m + 2) (⇑(1 : Perm (Fin (m + 2))))) :=
        DFunLike.congr_fun
          (FreeSemigroup.hom_ext (funext fun x ↦ by simp) :
            (lift v).comp (FreeSemigroup.map φ) = lift (v ∘ φ)) _
      rw [hcomp]
      refine congrArg (fun f ↦ lift f _) ?_
      ext t
      simp only [Function.comp_apply, w, φ]
      rcases lt_trichotomy t.1 (i₀.1 - 1) with hlt | heq | hgt
      · have ht1 : t < (⟨i₀.1 - 1, by omega⟩ : Fin (m + 2)) := hlt
        have ht2 : t.succ < (⟨i₀.1, by omega⟩ : Fin (m + 3)) := show t.1 + 1 < i₀.1 by omega
        rw [Fin.cycleRange_of_lt ht1,
          Fin.cycleIcc_of_ge_of_lt (show 1 ≤ t.succ.1 by simp) ht2]
        congr 1; apply Fin.ext
        rw [Fin.val_succ, Fin.val_add_one_of_lt (lt_of_lt_of_le ht1 (Fin.le_last _)),
          Fin.val_add_one_of_lt (lt_of_lt_of_le ht2 (Fin.le_last _)), Fin.val_succ]
      · have ht1 : t = ⟨(⟨i₀.1 - 1, by omega⟩ : Fin (m + 1)).1, by omega⟩ := Fin.ext heq
        have hle1 : (⟨1, by omega⟩ : Fin (m + 3)) ≤ ⟨i₀.1, by omega⟩ := show 1 ≤ i₀.1 by omega
        have ht2 : (⟨i₀.1 - 1, by omega⟩ : Fin (m + 2)).succ = ⟨i₀.1, by omega⟩ :=
          Fin.ext (by simp; omega)
        simp only [ht1, Fin.cycleRange_self, ht2, Fin.cycleIcc_of_last hle1]
        rfl
      · have ht1 : (⟨i₀.1 - 1, by omega⟩ : Fin (m + 2)) < t := hgt
        have ht2 : (⟨i₀.1, by omega⟩ : Fin (m + 3)) < t.succ := show i₀.1 < t.1 + 1 by omega
        rw [Fin.cycleRange_of_gt ht1, Fin.cycleIcc_of_gt ht2]
    rw [hL', hcr, hR']
  rw [← hlhs, ← hrhs]; exact hv

private lemma firstBlock_four_le_permSubgroup_add_two {n : ℕ} (hn4 : 4 ≤ n) {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A (by omega : 0 < n) σ) (hσ0 : σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩) :
    firstBlockSubgroup (n + 2) 4 ≤ permSubgroup F A (by omega : 0 < n + 2) := by
  have hn : 0 < n := by omega
  by_cases h2 : 2 ≤ (σ ⟨0, hn⟩).1
  · intro τ hτ
    exact firstBlock_le_permSubgroup_add_two hσ hσ0 τ fun x hx ↦
      (mem_firstBlockSubgroup.mp hτ) x (by omega)
  · have hσ01 : σ ⟨0, hn⟩ = ⟨1, by omega⟩ := Fin.ext (by
      have hne : (σ ⟨0, hn⟩).1 ≠ 0 := fun h ↦ hσ0 (Fin.ext h)
      change (σ ⟨0, hn⟩).1 = 1; omega)
    by_cases hsq : (σ * σ) ⟨0, hn⟩ ≠ ⟨0, hn⟩
    · have hsq_ge : 2 ≤ ((σ * σ) ⟨0, hn⟩).1 := by
        have hne0 : ((σ * σ) ⟨0, hn⟩).1 ≠ 0 := fun h ↦ hsq (Fin.ext h)
        have hne1 : ((σ * σ) ⟨0, hn⟩).1 ≠ 1 := by
          intro h
          have heq : σ (σ ⟨0, hn⟩) = σ ⟨0, hn⟩ := by
            rw [hσ01]; exact Fin.ext (by simpa [Equiv.Perm.mul_apply, hσ01] using h)
          exact hσ0 (σ.injective heq)
        omega
      have hσ2 : SatisfiesPermId F A hn (σ * σ) := satisfiesPermId_mul hn hσ hσ
      intro τ hτ
      exact firstBlock_le_permSubgroup_add_two hσ2 hsq τ fun x hx ↦
        (mem_firstBlockSubgroup.mp hτ) x (by omega)
    · push Not at hsq
      have hσ10 : σ ⟨1, by omega⟩ = ⟨0, hn⟩ := by
        simpa [Equiv.Perm.mul_apply, hσ01] using hsq
      have hcyc := lift_update_second_of_swap01 (by omega : 3 ≤ n) hσ hσ01 hσ10
      have h01 : swap (⟨0, by omega⟩ : Fin (n + 1)) ⟨1, by omega⟩ ∈
          permSubgroup F A (Nat.succ_pos n) := by
        have hc := cycleRange_mem_permSubgroup_succ hσ hσ0
        have heq : Fin.cycleRange (⟨(σ ⟨0, hn⟩).1, by omega⟩ : Fin (n + 1)) =
            swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
          have hval1 : (⟨(σ ⟨0, hn⟩).1, by omega⟩ : Fin (n + 1)) = ⟨1, by omega⟩ :=
            Fin.ext (by change (σ ⟨0, hn⟩).1 = 1; rw [hσ01])
          rw [hval1]
          ext x
          by_cases hx0 : x = ⟨0, by omega⟩
          · rw [hx0, Fin.cycleRange_of_lt (show (0 : ℕ) < 1 by omega), Equiv.swap_apply_left,
              Fin.val_add_one_of_lt (show (⟨0, by omega⟩ : Fin (n + 1)) < Fin.last n by
                change 0 < n; omega)]
          · by_cases hx1 : x = ⟨1, by omega⟩
            · rw [hx1, Fin.cycleRange_self, Equiv.swap_apply_right]; rfl
            · have hgt : (⟨1, by omega⟩ : Fin (n + 1)) < x := by
                change 1 < x.1
                have h0 : x.1 ≠ 0 := fun h ↦ hx0 (Fin.ext h)
                have h1 : x.1 ≠ 1 := fun h ↦ hx1 (Fin.ext h)
                omega
              rw [Fin.cycleRange_of_gt hgt, Equiv.swap_apply_of_ne_of_ne hx0 hx1]
        rwa [heq] at hc
      have hi₀_ge : 2 ≤ (σ ⟨2, by omega⟩).1 := by
        by_contra h
        rcases (by omega : (σ ⟨2, by omega⟩).1 = 0 ∨ (σ ⟨2, by omega⟩).1 = 1) with h0' | h1'
        · have := σ.injective ((Fin.ext h0' : σ ⟨2, by omega⟩ = ⟨0, hn⟩).trans hσ10.symm)
          simp [Fin.ext_iff] at this
        · have := σ.injective ((Fin.ext h1' : σ ⟨2, by omega⟩ = ⟨1, by omega⟩).trans hσ01.symm)
          simp [Fin.ext_iff] at this
      have hprod : swap (⟨0, by omega⟩ : Fin (n + 1)) ⟨1, by omega⟩ *
          Fin.cycleIcc ⟨1, by omega⟩ ⟨(σ ⟨2, by omega⟩).1, by omega⟩ =
          Fin.cycleRange ⟨(σ ⟨2, by omega⟩).1, by omega⟩ := by
        ext x
        simp only [Equiv.Perm.mul_apply]
        by_cases hx0 : x.1 = 0
        · have hx0' : x = ⟨0, by omega⟩ := Fin.ext hx0
          rw [hx0', Fin.cycleIcc_of_lt (show (0 : ℕ) < 1 by omega), Equiv.swap_apply_left,
            Fin.cycleRange_of_lt (show (0 : ℕ) < (σ ⟨2, by omega⟩).1 by omega),
            Fin.val_add_one_of_lt (show (⟨0, by omega⟩ : Fin (n + 1)) < Fin.last n by
              change 0 < n; omega)]
        · rcases lt_trichotomy x.1 (σ ⟨2, by omega⟩).1 with hlt | heq | hgt
          · have hlt' : x < (⟨(σ ⟨2, by omega⟩).1, by omega⟩ : Fin (n + 1)) := hlt
            have hx1 : (⟨1, by omega⟩ : Fin (n + 1)) ≤ x := show 1 ≤ x.1 by omega
            rw [Fin.cycleIcc_of_ge_of_lt hx1 hlt', Fin.cycleRange_of_lt hlt']
            have hval_add : (x + 1).1 = x.1 + 1 :=
              Fin.val_add_one_of_lt (lt_of_lt_of_le hlt' (Fin.le_last _))
            have hne0 : x + 1 ≠ ⟨0, by omega⟩ := fun h ↦ by
              have hv := congrArg Fin.val h; rw [hval_add] at hv; change x.1 + 1 = 0 at hv; omega
            have hne1 : x + 1 ≠ ⟨1, by omega⟩ := fun h ↦ by
              have hv := congrArg Fin.val h; rw [hval_add] at hv; change x.1 + 1 = 1 at hv; omega
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          · have hxeq : x = ⟨(σ ⟨2, by omega⟩).1, by omega⟩ := Fin.ext heq
            rw [hxeq, Fin.cycleIcc_of_last (show 1 ≤ (σ ⟨2, by omega⟩).1 by omega),
              Equiv.swap_apply_right, Fin.cycleRange_self]; rfl
          · have hgt' : (⟨(σ ⟨2, by omega⟩).1, by omega⟩ : Fin (n + 1)) < x := hgt
            rw [Fin.cycleIcc_of_gt hgt', Fin.cycleRange_of_gt hgt',
              Equiv.swap_apply_of_ne_of_ne
                (fun h ↦ by have hv := congrArg Fin.val h; change x.1 = 0 at hv; omega)
                (fun h ↦ by have hv := congrArg Fin.val h; change x.1 = 1 at hv; omega)]
      have hcr : Fin.cycleRange (⟨(σ ⟨2, by omega⟩).1, by omega⟩ : Fin (n + 1)) ∈
          permSubgroup F A (Nat.succ_pos n) := hprod ▸ Subgroup.mul_mem _ h01 hcyc
      have hfb3 : firstBlockSubgroup (n + 1) 3 ≤ permSubgroup F A (Nat.succ_pos n) := by
        intro τ hτ
        exact firstBlock_le_of_cycleRange_and_swap (a := (σ ⟨2, by omega⟩).1 + 1)
          (by omega) (by omega) (by simpa using hcr) h01 τ fun x hx ↦
            (mem_firstBlockSubgroup.mp hτ) x (by omega)
      have hinc := blockGenSubgroup_succ_le_permSubgroup (k := n + 1) (a := 3) (b := 0)
        (hk := Nat.succ_pos n) (by omega) (by omega) (by omega) (by omega)
        (blockGenSubgroup_le_iff.mpr ⟨hfb3, fun τ hτ ↦ by
          have h1 : τ = 1 := by
            ext x; exact congrArg Fin.val ((mem_lastBlockSubgroup.mp hτ) x (by omega))
          rw [h1]; exact Subgroup.one_mem _⟩)
      exact (firstBlockSubgroup_le_blockGenSubgroup (n + 2) 4 1).trans hinc

private lemma blockGenSubgroup_four_le_permSubgroup_ge_four {n : ℕ} (hn4 : 4 ≤ n)
    {σ : Perm (Fin n)} (hσ : SatisfiesPermId F A (by omega : 0 < n) σ)
    (hσ0 : σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩)
    (hσlast : σ ⟨n - 1, by omega⟩ ≠ ⟨n - 1, by omega⟩) :
    blockGenSubgroup (n + 2) 4 4 ≤ permSubgroup F A (by omega : 0 < n + 2) := by
  rw [blockGenSubgroup_le_iff]
  refine ⟨firstBlock_four_le_permSubgroup_add_two hn4 hσ hσ0, ?_⟩
  let σop : Perm (Fin n) := Fin.revPerm * σ * Fin.revPerm
  have hσop : SatisfiesPermId F Aᵐᵒᵖ (by omega : 0 < n) σop :=
    (satisfiesPermId_op_iff (by omega : 0 < n) σ).mpr hσ
  have hσop0 : σop ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
    intro heq; apply hσlast
    have h0 : Fin.revPerm (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
      Fin.ext (by simp [Fin.val_rev])
    have := congrArg Fin.revPerm heq
    simpa [σop, Equiv.Perm.mul_apply, h0] using this
  have hop := firstBlock_four_le_permSubgroup_add_two hn4 hσop hσop0
  intro τ hτ
  rw [mem_permSubgroup_iff, ← satisfiesPermId_op_iff (by omega : 0 < n + 2)]
  refine (mem_permSubgroup_iff _).mp (hop (mem_firstBlockSubgroup.mpr fun x hx ↦ ?_))
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
  rw [(mem_lastBlockSubgroup.mp hτ) (Fin.rev x) (by rw [Fin.val_rev]; omega), Fin.rev_rev]

private lemma closure_fin5_cL1_cR1 {H : Subgroup (Perm (Fin 5))}
    (ha : Fin.cycleRange (1 : Fin 5) ∈ H) (hb : Fin.cycleIcc (1 : Fin 5) 4 ∈ H) : H = ⊤ := by
  have hrot : finRotate 5 = Fin.cycleRange (1 : Fin 5) * Fin.cycleIcc (1 : Fin 5) 4 := by
    ext x; fin_cases x <;> decide
  have hsw : swap (0 : Fin 5) (finRotate 5 0) = Fin.cycleRange (1 : Fin 5) := by
    ext x; fin_cases x <;> decide
  rw [eq_top_iff, ← Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le (by omega))
    (support_finRotate_of_le (by omega)) (0 : Fin 5), Subgroup.closure_le]
  rintro g (rfl | rfl)
  · rw [hrot]; exact H.mul_mem ha hb
  · rw [hsw]; exact ha

private lemma closure_fin5_cL2_cR1 {H : Subgroup (Perm (Fin 5))}
    (ha : Fin.cycleRange (2 : Fin 5) ∈ H) (hb : Fin.cycleIcc (1 : Fin 5) 4 ∈ H) : H = ⊤ := by
  have hrot : finRotate 5 = Fin.cycleRange (2 : Fin 5) * (Fin.cycleIcc (1 : Fin 5) 4)⁻¹ *
      (Fin.cycleRange (2 : Fin 5))⁻¹ * (Fin.cycleIcc (1 : Fin 5) 4)⁻¹ *
      (Fin.cycleRange (2 : Fin 5))⁻¹ := by
    ext x; fin_cases x <;> decide
  have hsw : swap (1 : Fin 5) (finRotate 5 1) = Fin.cycleIcc (1 : Fin 5) 4 *
      Fin.cycleRange (2 : Fin 5) * Fin.cycleIcc (1 : Fin 5) 4 *
      Fin.cycleRange (2 : Fin 5) * Fin.cycleIcc (1 : Fin 5) 4 := by
    ext x; fin_cases x <;> decide
  rw [eq_top_iff, ← Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le (by omega))
    (support_finRotate_of_le (by omega)) (1 : Fin 5), Subgroup.closure_le]
  rintro g (rfl | rfl)
  · rw [hrot]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem ha (H.inv_mem hb)) (H.inv_mem ha))
      (H.inv_mem hb)) (H.inv_mem ha)
  · rw [hsw]; exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hb ha) hb) ha) hb

private lemma closure_fin5_cL3_cR1 {H : Subgroup (Perm (Fin 5))}
    (ha : Fin.cycleRange (3 : Fin 5) ∈ H) (hb : Fin.cycleIcc (1 : Fin 5) 4 ∈ H) : H = ⊤ := by
  have hrot : finRotate 5 = (Fin.cycleRange (3 : Fin 5))⁻¹ * (Fin.cycleIcc (1 : Fin 5) 4)⁻¹ *
      (Fin.cycleRange (3 : Fin 5))⁻¹ * (Fin.cycleIcc (1 : Fin 5) 4)⁻¹ := by
    ext x; fin_cases x <;> decide
  have hsw : swap (1 : Fin 5) (finRotate 5 1) = Fin.cycleRange (3 : Fin 5) *
      Fin.cycleIcc (1 : Fin 5) 4 * Fin.cycleIcc (1 : Fin 5) 4 *
      Fin.cycleRange (3 : Fin 5) * Fin.cycleIcc (1 : Fin 5) 4 := by
    ext x; fin_cases x <;> decide
  rw [eq_top_iff, ← Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le (by omega))
    (support_finRotate_of_le (by omega)) (1 : Fin 5), Subgroup.closure_le]
  rintro g (rfl | rfl)
  · rw [hrot]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem ha) (H.inv_mem hb)) (H.inv_mem ha))
      (H.inv_mem hb)
  · rw [hsw]; exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem ha hb) hb) ha) hb

/-- Case `n = 2` of Theorem `thm:main`: `σ = (0 1)` implies commutativity (degree `2`, hence `3`).
-/
theorem isEventuallyCommutativeDeg_of_not_fix_endpoints_two {σ : Perm (Fin 2)}
    (hσ : SatisfiesPermId F A (by omega : 0 < 2) σ) (hσ0 : σ 0 ≠ 0) :
    IsEventuallyCommutativeDeg F A 3 := by
  have h1 : σ 0 = 1 := by
    generalize hv : σ 0 = v; fin_cases v
    · exact (hσ0 hv).elim
    · rfl
  have h2 : σ 1 = 0 := by
    generalize hv : σ 1 = v; fin_cases v
    · rfl
    · exact absurd (σ.injective (hv.trans h1.symm)) (by decide)
  have hσeq : σ = Fin.revPerm := by
    apply Equiv.ext; intro x; fin_cases x
    · exact h1
    · exact h2
  have hgc : IsGeneralizedCommutative F A 2 :=
    (isGeneralizedCommutative_iff 2).mpr ⟨by omega, fun _ ↦ hσeq ▸ hσ⟩
  exact isEventuallyCommutativeDeg_of_isGeneralizedCommutative_of_mod_ne_one
    (by decide) hgc

/-- Case `n = 3` of Theorem `thm:main` (`main.tex:380`): any `σ ∈ S_3` fixing neither `0` nor `2`
implies eventual commutativity of degree `4`. -/
theorem isEventuallyCommutativeDeg_of_not_fix_endpoints_three {σ : Perm (Fin 3)}
    (hσ : SatisfiesPermId F A (by omega : 0 < 3) σ) (hσ0 : σ 0 ≠ 0) (hσ2 : σ 2 ≠ 2) :
    IsEventuallyCommutativeDeg F A 4 := by
  have hcases : σ = Fin.revPerm ∨ σ = finRotate 3 ∨ σ = (finRotate 3)⁻¹ := by
    generalize h0 : σ 0 = v0; generalize h1 : σ 1 = v1; generalize h2 : σ 2 = v2
    fin_cases v0 <;> fin_cases v1 <;> fin_cases v2
    all_goals try exact (hσ0 h0).elim
    all_goals try exact (hσ2 h2).elim
    all_goals try exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    all_goals try exact absurd (σ.injective (h0.trans h2.symm)) (by decide)
    all_goals try exact absurd (σ.injective (h1.trans h2.symm)) (by decide)
    · right; left; apply Equiv.ext; intro x; fin_cases x <;> [exact h0; exact h1; exact h2]
    · right; right; apply Equiv.ext; intro x; fin_cases x <;> [exact h0; exact h1; exact h2]
    · left; apply Equiv.ext; intro x; fin_cases x <;> [exact h0; exact h1; exact h2]
  rcases hcases with rfl | rfl | rfl
  · exact isEventuallyCommutativeDeg_of_isGeneralizedCommutative_of_mod_ne_one
      (by decide) ((isGeneralizedCommutative_iff 3).mpr ⟨by omega, fun _ ↦ hσ⟩)
  · exact isEventuallyCommutativeDeg_of_finRotate (by omega) hσ
  · exact isEventuallyCommutativeDeg_of_finRotate (by omega)
      (by simpa using satisfiesPermId_inv (by omega : 0 < 3) hσ)

/-- Lemma `lem:S44` (`main.tex:357-375`): if `A` satisfies `f_σ` where `σ ∈ S_n` fixes neither
`0` nor `n - 1`, then `S(n + 2; 4, 4) ≤ H_{n + 2}`. -/
theorem blockGenSubgroup_four_le_permSubgroup {n : ℕ} {hn : 0 < n} {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ) (hσ0 : σ ⟨0, hn⟩ ≠ ⟨0, hn⟩)
    (hσlast : σ ⟨n - 1, by omega⟩ ≠ ⟨n - 1, by omega⟩) :
    blockGenSubgroup (n + 2) 4 4 ≤ permSubgroup F A (by omega : 0 < n + 2) := by
  by_cases hn4 : 4 ≤ n
  · exact blockGenSubgroup_four_le_permSubgroup_ge_four hn4 hσ hσ0 hσlast
  · rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl
    · exact absurd (Subsingleton.elim _ _) hσ0
    · have hec4 : IsEventuallyCommutativeDeg F A 4 :=
        isEventuallyCommutativeDeg_succ (isEventuallyCommutativeDeg_of_not_fix_endpoints_two hσ hσ0)
      rw [(isEventuallyCommutativeDeg_iff_permSubgroup_eq_top (by omega : 2 ≤ 4)).mp hec4]
      exact le_top
    · have hec5 : IsEventuallyCommutativeDeg F A 5 :=
        isEventuallyCommutativeDeg_succ
          (isEventuallyCommutativeDeg_of_not_fix_endpoints_three hσ hσ0 hσlast)
      rw [(isEventuallyCommutativeDeg_iff_permSubgroup_eq_top (by omega : 2 ≤ 5)).mp hec5]
      exact le_top

/-- Case `n = 4` of Theorem `thm:main` (sharp repair for `σ ≠ (13)(24)`): if `σ ∈ S_4` fixes
neither `0` nor `3` and `σ ≠ swap 0 2 * swap 1 3`, then `A` is eventually commutative of degree
`5`. -/
theorem isEventuallyCommutativeDeg_of_not_fix_endpoints_four_of_ne {σ : Perm (Fin 4)}
    (hσ : SatisfiesPermId F A (by omega : 0 < 4) σ) (hσ0 : σ 0 ≠ 0) (hσ3 : σ 3 ≠ 3)
    (hne : σ ≠ swap (0 : Fin 4) 2 * swap 1 3) :
    IsEventuallyCommutativeDeg F A 5 := by
  rw [isEventuallyCommutativeDeg_iff_permSubgroup_eq_top (by omega : 2 ≤ 5)]
  have hcL := cycleRange_mem_permSubgroup_succ hσ hσ0
  have hcR := cycleIcc_mem_permSubgroup_succ hσ hσ3
  have hop_top :
      permSubgroup F Aᵐᵒᵖ (by omega : 0 < 5) = ⊤ → permSubgroup F A (by omega : 0 < 5) = ⊤ := by
    intro htop
    rw [Subgroup.eq_top_iff'] at htop ⊢
    intro τ
    rw [mem_permSubgroup_iff, ← satisfiesPermId_op_iff (by omega : 0 < 5)]
    exact (mem_permSubgroup_iff _).mp (htop _)
  let s1234 : Perm (Fin 4) := swap (0 : Fin 4) 1 * swap 2 3
  by_cases h1234 : σ = s1234
  · subst h1234
    have hs01 : swap (0 : Fin 5) 1 ∈ permSubgroup F A (by omega : 0 < 5) := by
      have heq : Fin.cycleRange (⟨(s1234 ⟨0, by omega⟩).1, by omega⟩ : Fin 5) = swap 0 1 := by
        ext x; fin_cases x <;> decide
      exact heq ▸ hcL
    have hs34 : swap (3 : Fin 5) 4 ∈ permSubgroup F A (by omega : 0 < 5) := by
      have heq : Fin.cycleIcc (⟨(s1234 ⟨4 - 1, by omega⟩).1 + 1, by omega⟩ : Fin 5) (Fin.last 4) =
          swap 3 4 := by ext x; fin_cases x <;> decide
      exact heq ▸ hcR
    have ht0 : permStep 0 s1234 ∈ permSubgroup F A (by omega : 0 < 5) :=
      (mem_permSubgroup_iff _).mpr (satisfiesPermId_permStep (by omega : 0 < 4) 0 hσ)
    have ht5 : permStep (Fin.last 5) s1234 ∈ permSubgroup F A (by omega : 0 < 5) :=
      (mem_permSubgroup_iff _).mpr (satisfiesPermId_permStep (by omega : 0 < 4) (Fin.last 5) hσ)
    have hs12 : swap (1 : Fin 5) 2 = permStep 0 s1234 * swap 3 4 := by
      apply Equiv.ext; intro x
      refine Fin.cases ?_ (fun y ↦ ?_) x
      · rw [Equiv.Perm.mul_apply, show (swap (3 : Fin 5) 4) 0 = 0 by decide,
          permStep_zero_apply_zero]; decide
      · rw [Equiv.Perm.mul_apply,
          show (swap (3 : Fin 5) 4) y.succ = ((swap (2 : Fin 4) 3) y).succ by
            fin_cases y <;> decide,
          permStep_zero_apply_succ]
        fin_cases y <;> decide
    have hs23 : swap (2 : Fin 5) 3 = swap 0 1 * permStep (Fin.last 5) s1234 := by
      apply Equiv.ext; intro x
      refine Fin.lastCases ?_ (fun y ↦ ?_) x
      · rw [Equiv.Perm.mul_apply, permStep_last_apply_last]; decide
      · rw [Equiv.Perm.mul_apply, permStep_last_apply_castSucc]
        fin_cases y <;> decide
    have hmem12 : swap (1 : Fin 5) 2 ∈ permSubgroup F A (by omega : 0 < 5) :=
      hs12 ▸ Subgroup.mul_mem _ ht0 hs34
    have hmem23 : swap (2 : Fin 5) 3 ∈ permSubgroup F A (by omega : 0 < 5) :=
      hs23 ▸ Subgroup.mul_mem _ hs01 ht5
    have hfb : firstBlockSubgroup 5 5 ≤ permSubgroup F A (by omega : 0 < 5) := by
      refine firstBlockSubgroup_le_of_adj_swaps le_rfl fun i hi ↦ ?_
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact hs01
      · exact hmem12
      · exact hmem23
      · exact hs34
    rw [eq_top_iff]; intro τ _; exact hfb (mem_firstBlockSubgroup.mpr fun x hx ↦ by omega)
  · by_cases hsq : σ * σ = Fin.revPerm
    · have hgc : IsGeneralizedCommutative F A 4 :=
        (isGeneralizedCommutative_iff 4).mpr ⟨by omega, fun _ ↦ hsq ▸ satisfiesPermId_mul _ hσ hσ⟩
      exact (isEventuallyCommutativeDeg_iff_permSubgroup_eq_top (by omega : 2 ≤ 5)).mp
        (isEventuallyCommutativeDeg_of_isGeneralizedCommutative_of_mod_ne_one (by decide) hgc)
    · have hpair : (σ 0 = 1 ∧ σ 3 = 0) ∨ (σ 0 = 2 ∧ σ 3 = 0) ∨ (σ 0 = 3 ∧ σ 3 = 0) ∨
          (σ 0 = 3 ∧ σ 3 = 1) ∨ (σ 0 = 3 ∧ σ 3 = 2) := by
        generalize h0 : σ 0 = v0; generalize h3 : σ 3 = v3
        fin_cases v0 <;> fin_cases v3 <;> dsimp only at h0 h3 ⊢
        all_goals try exact (hσ0 h0).elim
        all_goals try exact (hσ3 h3).elim
        all_goals try exact absurd (σ.injective (h0.trans h3.symm)) (by decide)
        all_goals try exact Or.inl ⟨rfl, rfl⟩
        all_goals try exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        all_goals try exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        all_goals try exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        all_goals try exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        · generalize h1 : σ 1 = v1; generalize h2 : σ 2 = v2
          fin_cases v1 <;> fin_cases v2 <;> dsimp only at h1 h2
          all_goals try exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
          all_goals try exact absurd (σ.injective (h0.trans h2.symm)) (by decide)
          all_goals try exact absurd (σ.injective (h1.trans h2.symm)) (by decide)
          all_goals try exact absurd (σ.injective (h1.trans h3.symm)) (by decide)
          all_goals try exact absurd (σ.injective (h2.trans h3.symm)) (by decide)
          · exact (h1234 (by
              apply Equiv.ext; intro x
              fin_cases x
              · exact h0.trans (by decide)
              · exact h1.trans (by decide)
              · exact h2.trans (by decide)
              · exact h3.trans (by decide))).elim
          · exact (hsq (by
              apply Equiv.ext; intro x
              fin_cases x <;> simp [Equiv.Perm.mul_apply, h0, h1, h2, h3])).elim
        · generalize h1 : σ 1 = v1; generalize h2 : σ 2 = v2
          fin_cases v1 <;> fin_cases v2 <;> dsimp only at h1 h2
          all_goals try exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
          all_goals try exact absurd (σ.injective (h0.trans h2.symm)) (by decide)
          all_goals try exact absurd (σ.injective (h1.trans h2.symm)) (by decide)
          all_goals try exact absurd (σ.injective (h1.trans h3.symm)) (by decide)
          all_goals try exact absurd (σ.injective (h2.trans h3.symm)) (by decide)
          · exact (hsq (by
              apply Equiv.ext; intro x
              fin_cases x <;> simp [Equiv.Perm.mul_apply, h0, h1, h2, h3])).elim
          · exact (hne (by
              apply Equiv.ext; intro x
              fin_cases x
              · exact h0.trans (by decide)
              · exact h1.trans (by decide)
              · exact h2.trans (by decide)
              · exact h3.trans (by decide))).elim
      rcases hpair with ⟨h0, h3⟩ | ⟨h0, h3⟩ | ⟨h0, h3⟩ | ⟨h0, h3⟩ | ⟨h0, h3⟩
      · exact closure_fin5_cL1_cR1 (by simpa [h0] using hcL) (by simpa [h3] using hcR)
      · exact closure_fin5_cL2_cR1 (by simpa [h0] using hcL) (by simpa [h3] using hcR)
      · exact closure_fin5_cL3_cR1 (by simpa [h0] using hcL) (by simpa [h3] using hcR)
      · refine hop_top ?_
        let τ : Perm (Fin 4) := Fin.revPerm * σ * Fin.revPerm
        have hσop : SatisfiesPermId F Aᵐᵒᵖ (by omega : 0 < 4) τ :=
          (satisfiesPermId_op_iff (by omega : 0 < 4) σ).mpr hσ
        have hop0 : τ 0 = 2 := by
          change Fin.revPerm (σ (Fin.revPerm 0)) = 2
          rw [show (Fin.revPerm (0 : Fin 4)) = 3 by decide, h3]; decide
        have hop3 : τ 3 = 0 := by
          change Fin.revPerm (σ (Fin.revPerm 3)) = 0
          rw [show (Fin.revPerm (3 : Fin 4)) = 0 by decide, h0]; decide
        have hcLop := cycleRange_mem_permSubgroup_succ hσop
          (show τ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ from by change τ 0 ≠ 0; rw [hop0]; decide)
        have hcRop := cycleIcc_mem_permSubgroup_succ hσop
          (show τ ⟨4 - 1, by omega⟩ ≠ ⟨4 - 1, by omega⟩ from by change τ 3 ≠ 3; rw [hop3]; decide)
        have hcL' : Fin.cycleRange (2 : Fin 5) ∈ permSubgroup F Aᵐᵒᵖ (by omega : 0 < 5) := by
          convert hcLop using 2; apply Fin.ext; exact (congrArg Fin.val hop0).symm
        have hcR' : Fin.cycleIcc (1 : Fin 5) (4 : Fin 5) ∈
            permSubgroup F Aᵐᵒᵖ (by omega : 0 < 5) := by
          convert hcRop using 2
          · apply Fin.ext; change 1 = (τ 3).1 + 1; rw [hop3]; rfl
          · rfl
        exact closure_fin5_cL2_cR1 hcL' hcR'
      · refine hop_top ?_
        let τ : Perm (Fin 4) := Fin.revPerm * σ * Fin.revPerm
        have hσop : SatisfiesPermId F Aᵐᵒᵖ (by omega : 0 < 4) τ :=
          (satisfiesPermId_op_iff (by omega : 0 < 4) σ).mpr hσ
        have hop0 : τ 0 = 1 := by
          change Fin.revPerm (σ (Fin.revPerm 0)) = 1
          rw [show (Fin.revPerm (0 : Fin 4)) = 3 by decide, h3]; decide
        have hop3 : τ 3 = 0 := by
          change Fin.revPerm (σ (Fin.revPerm 3)) = 0
          rw [show (Fin.revPerm (3 : Fin 4)) = 0 by decide, h0]; decide
        have hcLop := cycleRange_mem_permSubgroup_succ hσop
          (show τ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ from by change τ 0 ≠ 0; rw [hop0]; decide)
        have hcRop := cycleIcc_mem_permSubgroup_succ hσop
          (show τ ⟨4 - 1, by omega⟩ ≠ ⟨4 - 1, by omega⟩ from by change τ 3 ≠ 3; rw [hop3]; decide)
        have hcL' : Fin.cycleRange (1 : Fin 5) ∈ permSubgroup F Aᵐᵒᵖ (by omega : 0 < 5) := by
          convert hcLop using 2; apply Fin.ext; exact (congrArg Fin.val hop0).symm
        have hcR' : Fin.cycleIcc (1 : Fin 5) (4 : Fin 5) ∈
            permSubgroup F Aᵐᵒᵖ (by omega : 0 < 5) := by
          convert hcRop using 2
          · apply Fin.ext; change 1 = (τ 3).1 + 1; rw [hop3]; rfl
          · rfl
        exact closure_fin5_cL1_cR1 hcL' hcR'

/-- Case `n = 4` of Theorem `thm:main` (unconditional repair): every `σ ∈ S_4` fixing neither `0`
nor `3` implies eventual commutativity of degree `6` (`n + 2`). -/
theorem isEventuallyCommutativeDeg_of_not_fix_endpoints_four {σ : Perm (Fin 4)}
    (hσ : SatisfiesPermId F A (by omega : 0 < 4) σ) (hσ0 : σ 0 ≠ 0) (hσ3 : σ 3 ≠ 3) :
    IsEventuallyCommutativeDeg F A 6 := by
  have hs44 := blockGenSubgroup_four_le_permSubgroup hσ hσ0 hσ3
  rw [blockGenSubgroup_eq_top_of_lt_add (by omega : 6 < 4 + 4), top_le_iff] at hs44
  exact (isEventuallyCommutativeDeg_iff_permSubgroup_eq_top (by omega : 2 ≤ 6)).mpr hs44

/-- Case `n ≥ 5` of Theorem `thm:main` (`main.tex:379-389`): any `σ ∈ S_n` fixing neither `0` nor
`n - 1` implies eventual commutativity of degree `2 * n - 3`. -/
theorem isEventuallyCommutativeDeg_of_not_fix_endpoints_ge_five {n : ℕ} (hn5 : 5 ≤ n)
    {σ : Perm (Fin n)} (hσ : SatisfiesPermId F A (by omega : 0 < n) σ)
    (hσ0 : σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩) (hσlast : σ ⟨n - 1, by omega⟩ ≠ ⟨n - 1, by omega⟩) :
    IsEventuallyCommutativeDeg F A (2 * n - 3) := by
  have hiter : ∀ b : ℕ, b ≤ n - 5 →
      blockGenSubgroup (n + 2 + b) (4 + b) (4 + b) ≤
        permSubgroup F A (by omega : 0 < n + 2 + b) := by
    intro b hb
    induction b with
    | zero => exact blockGenSubgroup_four_le_permSubgroup hσ hσ0 hσlast
    | succ b ih =>
      have hstep := blockGenSubgroup_succ_le_permSubgroup (k := n + 2 + b) (a := 4 + b)
        (b := 4 + b) (hk := by omega) (by omega) (by omega) (by omega) (by omega) (ih (by omega))
      exact hstep
  have hfinal := hiter (n - 5) le_rfl
  have htop : blockGenSubgroup (n + 2 + (n - 5)) (4 + (n - 5)) (4 + (n - 5)) = ⊤ :=
    blockGenSubgroup_eq_top_of_lt_add (by omega)
  rw [htop, top_le_iff] at hfinal
  have hdeg : n + 2 + (n - 5) = 2 * n - 3 := by omega
  have hec := (isEventuallyCommutativeDeg_iff_permSubgroup_eq_top
    (by omega : 2 ≤ n + 2 + (n - 5))).mpr hfinal
  rwa [hdeg] at hec

/-- Unified Theorem `thm:main` (`main.tex:379-389`, with sharp repair at `n = 4, σ = (13)(24)`):
every algebra satisfying `f_σ` (`σ ∈ S_n` fixing neither `0` nor `n - 1`) is eventually
commutative of degree `3` (`n = 2`), `4` (`n = 3`), `5` (`n = 4, σ ≠ (13)(24)`), `6`
(`n = 4, σ = (13)(24)`), or `2n - 3` (`n ≥ 5`). -/
theorem main_eventual_commutativity {n : ℕ} {hn : 0 < n} {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ) (hσ0 : σ ⟨0, hn⟩ ≠ ⟨0, hn⟩)
    (hσlast : σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    (n = 2 → IsEventuallyCommutativeDeg F A 3) ∧
    (n = 3 → IsEventuallyCommutativeDeg F A 4) ∧
    (∀ h4 : n = 4, (h4 ▸ σ) ≠ swap (0 : Fin 4) 2 * swap 1 3 →
      IsEventuallyCommutativeDeg F A 5) ∧
    (n = 4 → IsEventuallyCommutativeDeg F A 6) ∧
    (5 ≤ n → IsEventuallyCommutativeDeg F A (2 * n - 3)) :=
  ⟨fun h2 ↦ by subst h2; exact isEventuallyCommutativeDeg_of_not_fix_endpoints_two hσ hσ0,
   fun h3 ↦ by subst h3; exact isEventuallyCommutativeDeg_of_not_fix_endpoints_three hσ hσ0 hσlast,
   fun h4 hne ↦ by
     subst h4
     exact isEventuallyCommutativeDeg_of_not_fix_endpoints_four_of_ne hσ hσ0 hσlast hne,
   fun h4 ↦ by subst h4; exact isEventuallyCommutativeDeg_of_not_fix_endpoints_four hσ hσ0 hσlast,
   fun hn5 ↦ isEventuallyCommutativeDeg_of_not_fix_endpoints_ge_five hn5 hσ hσ0 hσlast⟩

end LemS44AndMain

/-! ### 2. Sharpness Lemma and Sharpness Theorem (`main.tex:393-423`) -/

section Sharpness

/-- Sharpness invariance Lemma (`main.tex:393-409`): if `σ ∈ S(n; a, a)` and `2 * a + 1 ≤ n`,
then `permStep i σ ∈ S(n + 1; a + 1, a + 1)` for every `i : Fin (n + 2)`. -/
theorem permStep_mem_blockGenSubgroup_symm {n a : ℕ} {σ : Perm (Fin n)}
    (hσ : σ ∈ blockGenSubgroup n a a) (hna : 2 * a + 1 ≤ n) (i : Fin (n + 2)) :
    permStep i σ ∈ blockGenSubgroup (n + 1) (a + 1) (a + 1) := by
  have ⟨hleft, hmid, hright⟩ := (mem_blockGenSubgroup_iff_of_add_le (by omega : a + a ≤ n)).mp hσ
  have hmid_inv : ∀ x : Fin n, a ≤ x.1 → x.1 < n - a → σ⁻¹ x = x := fun x h1 h2 ↦
    Equiv.Perm.inv_eq_iff_eq.mpr (hmid x h1 h2).symm
  have hleft_inv : ∀ x : Fin n, x.1 < a → (σ⁻¹ x).1 < a := fun x hx ↦
    ((mem_blockGenSubgroup_iff_of_add_le (by omega : a + a ≤ n)).mp
      ((blockGenSubgroup n a a).inv_mem hσ)).1 x hx
  have hright_inv : ∀ x : Fin n, n - a ≤ x.1 → n - a ≤ (σ⁻¹ x).1 := fun x hx ↦
    ((mem_blockGenSubgroup_iff_of_add_le (by omega : a + a ≤ n)).mp
      ((blockGenSubgroup n a a).inv_mem hσ)).2.2 x hx
  rw [mem_blockGenSubgroup_iff_of_add_le (by omega : a + 1 + (a + 1) ≤ n + 1)]
  refine Fin.cases ?_ (Fin.lastCases ?_ fun j ↦ ?_) i
  · refine ⟨fun x ↦ Fin.cases (fun _ ↦ by simp) (fun y hy ↦ ?_) x,
      fun x ↦ Fin.cases (fun h _ ↦ by simp at h) (fun y hy1 hy2 ↦ ?_) x,
      fun x ↦ Fin.cases (fun h ↦ by simp at h; omega) (fun y hy ↦ ?_) x⟩
    · rw [permStep_zero_apply_succ]; exact Nat.succ_lt_succ (hleft y (by simp at hy; omega))
    · rw [permStep_zero_apply_succ, hmid y (by simp at hy1; omega) (by simp at hy2; omega)]
    · rw [permStep_zero_apply_succ]
      by_cases hy' : y.1 < n - a
      · rw [hmid y (by simp at hy; omega) hy']; simp at hy ⊢; omega
      · have := hright y (le_of_not_gt hy'); simp; omega
  · rw [Fin.succ_last]
    refine ⟨fun x ↦ Fin.lastCases (fun h ↦ by simp at h; omega) (fun y hy ↦ ?_) x,
      fun x ↦ Fin.lastCases (fun _ h ↦ by simp at h; omega) (fun y hy1 hy2 ↦ ?_) x,
      fun x ↦ Fin.lastCases (fun _ ↦ by rw [permStep_last_apply_last]; simp)
        (fun y hy ↦ ?_) x⟩
    · rw [permStep_last_apply_castSucc]
      by_cases hy' : y.1 < a
      · exact Nat.lt_succ_of_lt (hleft y hy')
      · rw [hmid y (le_of_not_gt hy') (by simp at hy; omega)]; simp at hy ⊢; omega
    · rw [permStep_last_apply_castSucc, hmid y (by simp at hy1; omega) (by simp at hy2; omega)]
    · rw [permStep_last_apply_castSucc]
      have h1 := hright y (by simp at hy; omega)
      change n + 1 - (a + 1) ≤ (σ y).1; omega
  · let p : Fin (n + 1) := (σ⁻¹ j).succ
    let q : Fin (n + 1) := j.succ
    have hstep_p : permStep j.castSucc.succ σ p = q :=
      permStep_succ_castSucc_apply_inv_succ j σ
    have hstep_sa : ∀ k : Fin n, permStep j.castSucc.succ σ (p.succAbove k) = q.succAbove (σ k) :=
      permStep_succ_castSucc_apply_succAbove j σ
    have hval_sa : ∀ (r : Fin (n + 1)) (k : Fin n),
        (r.succAbove k).1 = if k.1 < r.1 then k.1 else k.1 + 1 := fun r k ↦ by
      by_cases hkr : k.castSucc < r
      · have hlt : k.1 < r.1 := hkr
        rw [Fin.succAbove_of_castSucc_lt _ _ hkr]; simp [hlt]
      · have hge : ¬ k.1 < r.1 := hkr
        rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hkr)]; simp [hge]
    have hpv : p.1 = (σ⁻¹ j).1 + 1 := rfl
    have hqv : q.1 = j.1 + 1 := rfl
    refine ⟨fun x hx ↦ ?_, fun x hx1 hx2 ↦ ?_, fun x hx ↦ ?_⟩
    · by_cases hxp : x = p
      · subst hxp; rw [hstep_p]
        have hj : (σ⁻¹ j).1 < a := by rw [hpv] at hx; omega
        have h1 := hleft (σ⁻¹ j) hj
        have happ : σ (σ⁻¹ j) = j := by simp
        rw [happ] at h1; rw [hqv]; omega
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hxp
        rw [hstep_sa, hval_sa]; rw [hval_sa] at hx
        by_cases hka : k.1 < a
        · have hσk := hleft k hka; split_ifs <;> omega
        · have hkeq : k.1 = a := by split_ifs at hx <;> omega
          have hkr : k.1 < p.1 := by split_ifs at hx <;> omega
          have hσk : σ k = k := hmid k (by omega) (by omega)
          have hjp : a ≤ (σ⁻¹ j).1 := by rw [hpv] at hkr; omega
          have hj : a ≤ j.1 := by
            by_contra hlt
            have := hleft_inv j (lt_of_not_ge hlt); omega
          rw [hσk]
          have hkq : k.1 < q.1 := by rw [hqv]; omega
          simp [hkq]; omega
    · by_cases hxp : x = p
      · subst hxp; rw [hstep_p]
        have hja : a ≤ (σ⁻¹ j).1 := by rw [hpv] at hx1; omega
        have hjb : (σ⁻¹ j).1 < n - a := by rw [hpv] at hx2; omega
        have hfix : σ⁻¹ j = j := hmid_inv j
          (by by_contra hlt; have := hleft_inv j (lt_of_not_ge hlt); omega)
          (by by_contra hge; have := hright_inv j (le_of_not_gt hge); omega)
        exact Fin.ext (by rw [hpv, hqv, hfix])
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hxp
        rw [hstep_sa]; apply Fin.ext; rw [hval_sa, hval_sa]
        rw [hval_sa] at hx1 hx2
        by_cases hkp : k.1 < p.1
        · simp only [hkp, ↓reduceIte] at hx1 hx2 ⊢
          have hσk : σ k = k := hmid k (by omega) (by omega)
          have hj_ge : k.1 < q.1 := by
            rw [hpv] at hkp; rw [hqv]
            by_cases hja : j.1 < a
            · have := hleft_inv j hja; omega
            · by_cases hjb : j.1 < n - a
              · rw [hmid_inv j (le_of_not_gt hja) hjb] at hkp; exact hkp
              · omega
          rw [hσk]; simp [hj_ge]
        · simp only [hkp, ↓reduceIte] at hx1 hx2 ⊢
          have hσk : σ k = k := hmid k (by omega) (by omega)
          have hj_le : ¬ k.1 < q.1 := by
            rw [hpv] at hkp; rw [hqv]
            by_cases hja : j.1 < a
            · omega
            · by_cases hjb : j.1 < n - a
              · rw [hmid_inv j (le_of_not_gt hja) hjb] at hkp; exact hkp
              · have := hright_inv j (le_of_not_gt hjb); omega
          rw [hσk]; simp [hj_le]
    · by_cases hxp : x = p
      · subst hxp; rw [hstep_p]
        have happ : σ (σ⁻¹ j) = j := by simp
        by_cases hj : n - a ≤ (σ⁻¹ j).1
        · have h1 := hright (σ⁻¹ j) hj; rw [happ] at h1
          rw [hqv]; omega
        · have hjeq : (σ⁻¹ j).1 = n - a - 1 := by rw [hpv] at hx; omega
          have hfix := hmid (σ⁻¹ j) (by omega) (by omega)
          rw [happ] at hfix
          have hjv : j.1 = n - a - 1 := by rw [hfix, hjeq]
          rw [hqv]; omega
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hxp
        rw [hstep_sa, hval_sa]; rw [hval_sa] at hx
        by_cases hkr : n - a ≤ k.1
        · have := hright k hkr; split_ifs <;> omega
        · have hkeq : k.1 = n - a - 1 := by split_ifs at hx <;> omega
          have hkp : ¬ k.1 < p.1 := by split_ifs at hx <;> omega
          have hσk : σ k = k := hmid k (by omega) (by omega)
          have hjp : (σ⁻¹ j).1 < n - a - 1 := by rw [hpv] at hkp; omega
          have hj : j.1 < n - a - 1 := by
            by_contra hge
            by_cases hjeq : j.1 = n - a - 1
            · have hfix := hmid_inv j (by omega) (by omega)
              rw [hfix] at hjp; omega
            · have := hright_inv j (by omega); omega
          rw [hσk]
          have hkq : ¬ k.1 < q.1 := by rw [hqv]; omega
          simp [hkq]; omega

/-- The permutation `(12)(n-1, n)` in `Equiv.Perm (Fin n)` for `4 ≤ n` (`main.tex:414`). -/
def twoDisjointSwaps (n : ℕ) (hn : 4 ≤ n) : Perm (Fin n) :=
  swap ⟨0, by omega⟩ ⟨1, by omega⟩ * swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩

/-- Definitional formula for `twoDisjointSwaps`. -/
theorem twoDisjointSwaps_def (n : ℕ) (hn : 4 ≤ n) :
    twoDisjointSwaps n hn =
      swap ⟨0, by omega⟩ ⟨1, by omega⟩ * swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ := by rfl

theorem twoDisjointSwaps_mem_blockGenSubgroup (n : ℕ) (hn : 4 ≤ n) :
    twoDisjointSwaps n hn ∈ blockGenSubgroup n 2 2 := by
  rw [twoDisjointSwaps_def]
  refine Subgroup.mul_mem _
    (firstBlockSubgroup_le_blockGenSubgroup n 2 2 (mem_firstBlockSubgroup.mpr fun x hx ↦
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega)
        (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega)))
    (lastBlockSubgroup_le_blockGenSubgroup n 2 2 (mem_lastBlockSubgroup.mpr fun x hx ↦
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega)
        (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega)))

/-- Positive half of the Sharpness Theorem (`main.tex:413-416`): any algebra satisfying
`f_{(12)(n-1,n)}` (`4 ≤ n`) is eventually commutative of degree `2 * n - 3`. -/
theorem isEventuallyCommutativeDeg_of_twoDisjointSwaps {F A : Type*} [CommRing F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {n : ℕ} (hn : 4 ≤ n) (hA : SatisfiesPermId F A (by omega : 0 < n) (twoDisjointSwaps n hn)) :
    IsEventuallyCommutativeDeg F A (2 * n - 3) := by
  have h0 : twoDisjointSwaps n hn ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
    rw [twoDisjointSwaps_def, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (a := (⟨n - 2, by omega⟩ : Fin n)) (b := ⟨n - 1, by omega⟩)
        (fun h ↦ by have hv := congrArg Fin.val h; change 0 = n - 2 at hv; omega)
        (fun h ↦ by have hv := congrArg Fin.val h; change 0 = n - 1 at hv; omega),
      Equiv.swap_apply_left]
    intro h; have hv := congrArg Fin.val h; change 1 = 0 at hv; omega
  have hlast : twoDisjointSwaps n hn ⟨n - 1, by omega⟩ ≠ ⟨n - 1, by omega⟩ := by
    rw [twoDisjointSwaps_def, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (a := (⟨0, by omega⟩ : Fin n)) (b := ⟨1, by omega⟩)
        (fun h ↦ by have hv := congrArg Fin.val h; change n - 2 = 0 at hv; omega)
        (fun h ↦ by have hv := congrArg Fin.val h; change n - 2 = 1 at hv; omega)]
    intro h; have hv := congrArg Fin.val h; change n - 2 = n - 1 at hv; omega
  rcases eq_or_lt_of_le hn with rfl | hn5
  · exact isEventuallyCommutativeDeg_of_not_fix_endpoints_four_of_ne hA h0 hlast (by
      rw [twoDisjointSwaps_def]; intro h
      have h0' := congrArg (fun p : Perm (Fin 4) ↦ p 0) h
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h0')
  · exact isEventuallyCommutativeDeg_of_not_fix_endpoints_ge_five hn5 hA h0 hlast

/-- Negative half of the Sharpness Theorem (`main.tex:413-423`): over any nontrivial commutative
ring `F`, the universal algebra `FreeQuotient (nonUnitalTIdealSpan F {f_{(12)(n-1,n)}})` satisfies
`f_{(12)(n-1,n)}` (`4 ≤ n`), is eventually commutative of degree `2 * n - 3`, and is NOT
eventually commutative of any degree `k < 2 * n - 3`. -/
theorem sharpness_twoDisjointSwaps (F : Type*) [CommRing F] [Nontrivial F]
    {n : ℕ} (hn : 4 ≤ n) :
    let I := nonUnitalTIdealSpan F {permPolyNat F (by omega : 0 < n) (twoDisjointSwaps n hn)}
    SatisfiesPermId F (FreeQuotient I) (by omega : 0 < n) (twoDisjointSwaps n hn) ∧
    IsEventuallyCommutativeDeg F (FreeQuotient I) (2 * n - 3) ∧
    ∀ k : ℕ, k < 2 * n - 3 → ¬ IsEventuallyCommutativeDeg F (FreeQuotient I) k := by
  intro I
  have hsat : SatisfiesPermId F (FreeQuotient I) (by omega : 0 < n) (twoDisjointSwaps n hn) :=
    (satisfiesPermId_freeQuotient_iff _ _).mpr (subset_nonUnitalTIdealSpan rfl)
  refine ⟨hsat, isEventuallyCommutativeDeg_of_twoDisjointSwaps hn hsat, fun k hk hec ↦ ?_⟩
  have hk2 : 2 ≤ k := isEventuallyCommutativeDeg_le hec
  have hm : IsEventuallyCommutativeDeg F (FreeQuotient I) (max k n) :=
    isEventuallyCommutativeDeg_mono (le_max_left k n) hec
  have hmlt : max k n < 2 * n - 3 := max_lt hk (by omega)
  have hle : n ≤ max k n := le_max_right k n
  have hstep : ∀ {m : ℕ} (hnm : n ≤ m) {τ : Perm (Fin m)},
      τ ∈ iteratedPermStepSet {twoDisjointSwaps n hn} hnm →
      m < 2 * n - 3 → τ ∈ blockGenSubgroup m (2 + (m - n)) (2 + (m - n)) := by
    intro m hnm τ hτ
    refine iteratedPermStepSet_induction
      (p := fun {m} _ τ ↦ m < 2 * n - 3 → τ ∈ blockGenSubgroup m (2 + (m - n)) (2 + (m - n)))
      (fun σ hσ _ ↦ ?_) (fun σ hσ _ ↦ ?_) (fun {m'} hnm' i _ _ ih hm' ↦ ?_) hτ
    · rw [Set.mem_singleton_iff] at hσ; subst hσ
      simpa using twoDisjointSwaps_mem_blockGenSubgroup n hn
    · rw [Set.mem_singleton_iff] at hσ; subst hσ
      simpa using (blockGenSubgroup n 2 2).inv_mem (twoDisjointSwaps_mem_blockGenSubgroup n hn)
    · have hres := permStep_mem_blockGenSubgroup_symm (ih (by omega)) (by omega) i
      convert hres using 2 <;> omega
  have hsub_le : iteratedPermStepSubgroup {twoDisjointSwaps n hn} hle ≤
      blockGenSubgroup (max k n) (2 + (max k n - n)) (2 + (max k n - n)) :=
    iteratedPermStepSubgroup_le_of_subset fun τ hτ ↦ hstep hle hτ hmlt
  have htop := (isEventuallyCommutativeDeg_iff_permSubgroup_eq_top
    (by omega : 2 ≤ max k n)).mp hm
  have hIeq : I = nonUnitalTIdealSpan F
      (permPolyNat F (by omega : 0 < n) '' {twoDisjointSwaps n hn}) := by
    simp [I]
  have hps := permSubgroup_freeQuotient_permPolyNat_eq F (by omega : 0 < n) hle
    {twoDisjointSwaps n hn}
  rw [← hIeq, htop] at hps
  rw [← hps, top_le_iff] at hsub_le
  exact blockGenSubgroup_ne_top_of_add_le (by omega) (by omega) (by omega) hsub_le

end Sharpness

end Papers.arxiv_2407_09666
