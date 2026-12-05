module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Graves, "Pirashvili--Richter-type
   theorems for the reflexive and dihedral homology theories", arXiv:2401.12884,
   https://arxiv.org/abs/2401.12884, DOI: https://doi.org/10.5802/crmath.698. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12884.LodayFunctors

/-!
# Dihedral Loday Functor and Bar-Construction Bridges (Definition 4.5, Corollaries 9.3, 10.2)

This module formalizes:
* Fiber-list characterization helpers (`fiberLabeledList` on simplex degeneracies/faces,
  hyperoctahedral permutations, and reflexive reversals).
* The natural isomorphism `reflexiveOp_comp_reflexiveBar_iso : i ⋙ R(A, M) ≅ L(A, M)` on
  `ΔRᵒᵖ` used in Corollary 10.2.
* The cyclic shift operator `lodayCycleHom`, the dihedral Loday functor
  `lodayDihedral : ΔDᵒᵖ ⥤ Mod_k` (`L(A)`, Definition 4.5), and `dihedralHomologyAlg` (`HD_n(A)`).
* The natural isomorphism `dihedralOp_comp_hyperoctahedralBarIFas_iso : i ∘ D ⋙ H_A ≅ L(A)`
  (`H_A ∘ i ∘ D ≅ L(A)`, cf. Fiedorowicz `[Fie, Lemma 2.2]`) used in Corollary 9.3.
-/

public section

namespace Papers.arxiv_2401_12884

open CategoryTheory Opposite Simplicial PaperLib PaperLib.CategoryTheory
open scoped TensorProduct

/-! ### 1. Ordered Fiber-List Helpers for Generators -/

section FiberHelpers

private lemma list_eq_of_nodup_pairwise {α : Type*} {r : α → α → Prop} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂)
    (hp1 : l₁.Pairwise r) (hp2 : l₂.Pairwise r)
    (hasym : ∀ x ∈ l₁, ∀ y ∈ l₁, r x y → ¬ r y x) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y _ => have hy := (hmem y).mpr List.mem_cons_self; simp at hy
  | cons x xs ih =>
    cases l₂ with
    | nil => have hx := (hmem x).mp List.mem_cons_self; simp at hx
    | cons y ys =>
      have hx2 : x ∈ y :: ys := (hmem x).mp List.mem_cons_self
      have hy1 : y ∈ x :: xs := (hmem y).mpr List.mem_cons_self
      have hxy : x = y := by
        rcases List.mem_cons.mp hx2 with hxy | hxys
        · exact hxy
        · rcases List.mem_cons.mp hy1 with hyx | hyxs
          · exact hyx.symm
          · exact False.elim (hasym x List.mem_cons_self y (List.mem_cons_of_mem _ hyxs)
              ((List.pairwise_cons.mp hp1).1 y hyxs) ((List.pairwise_cons.mp hp2).1 x hxys))
      subst hxy
      congr 1
      refine ih (List.nodup_cons.mp h1).2 (List.nodup_cons.mp h2).2 ?_
        (List.pairwise_cons.mp hp1).2 (List.pairwise_cons.mp hp2).2
        (fun a ha b hb => hasym a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      intro z
      have hz := hmem z
      rw [List.mem_cons, List.mem_cons] at hz
      have hnx1 := (List.nodup_cons.mp h1).1
      have hnx2 := (List.nodup_cons.mp h2).1
      constructor
      · intro hzx
        rcases hz.mp (Or.inr hzx) with rfl | hzs
        · exact False.elim (hnx1 hzx)
        · exact hzs
      · intro hzs
        rcases hz.mpr (Or.inr hzs) with rfl | hzx
        · exact False.elim (hnx2 hzs)
        · exact hzx

private lemma fiberList_eq_nil {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y)
    (i : Fin (Y.len + 1)) (hnone : ∀ j, f.toFun j ≠ i) :
    InvolutiveNonCommSetCat.fiberList f i = [] := by
  cases hl : InvolutiveNonCommSetCat.fiberList f i with
  | nil => rfl
  | cons a _ =>
    have hm := (InvolutiveNonCommSetCat.mem_fiberList_iff f i a).mp (by rw [hl]; simp)
    exact False.elim (hnone a hm)

private lemma fiberLabeledList_eq_nil {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y)
    (i : Fin (Y.len + 1)) (hnone : ∀ j, f.toFun j ≠ i) :
    fiberLabeledList f i = [] := by
  rw [fiberLabeledList_def, fiberList_eq_nil f i hnone]; rfl

private lemma fiberList_eq_singleton {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y)
    (i : Fin (Y.len + 1)) (j₀ : Fin (X.len + 1)) (hiff : ∀ j, f.toFun j = i ↔ j = j₀) :
    InvolutiveNonCommSetCat.fiberList f i = [j₀] :=
  list_eq_of_nodup_pairwise
    (InvolutiveNonCommSetCat.nodup_fiberList f i) (List.nodup_singleton j₀)
    (fun j => by rw [InvolutiveNonCommSetCat.mem_fiberList_iff, hiff, List.mem_singleton])
    (InvolutiveNonCommSetCat.pairwise_fiberList f i) (List.pairwise_singleton _ _)
    (fun x _ y _ hxy hyx => f.lt_irrefl x (f.lt_trans hxy hyx))

private lemma fiberLabeledList_eq_singleton {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y)
    (i : Fin (Y.len + 1)) (j₀ : Fin (X.len + 1)) (hiff : ∀ j, f.toFun j = i ↔ j = j₀) :
    fiberLabeledList f i = [(j₀, f.sign j₀)] := by
  rw [fiberLabeledList_def, fiberList_eq_singleton f i j₀ hiff]; rfl

private lemma fiberList_eq_pair {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y)
    (i : Fin (Y.len + 1)) (j₁ j₂ : Fin (X.len + 1)) (hlt : f.lt j₁ j₂)
    (hiff : ∀ j, f.toFun j = i ↔ j = j₁ ∨ j = j₂) :
    InvolutiveNonCommSetCat.fiberList f i = [j₁, j₂] := by
  have hne : j₁ ≠ j₂ := fun h => f.lt_irrefl j₁ (h ▸ hlt)
  refine list_eq_of_nodup_pairwise
    (InvolutiveNonCommSetCat.nodup_fiberList f i) (by simp [hne])
    (fun j => by rw [InvolutiveNonCommSetCat.mem_fiberList_iff, hiff, List.mem_cons,
      List.mem_singleton])
    (InvolutiveNonCommSetCat.pairwise_fiberList f i) (by simp [hlt])
    (fun x _ y _ hxy hyx => f.lt_irrefl x (f.lt_trans hxy hyx))

private lemma fiberLabeledList_eq_pair {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y)
    (i : Fin (Y.len + 1)) (j₁ j₂ : Fin (X.len + 1)) (hlt : f.lt j₁ j₂)
    (hiff : ∀ j, f.toFun j = i ↔ j = j₁ ∨ j = j₂) :
    fiberLabeledList f i = [(j₁, f.sign j₁), (j₂, f.sign j₂)] := by
  rw [fiberLabeledList_def, fiberList_eq_pair f i j₁ j₂ hlt hiff]; rfl

private lemma fiberLabeledList_ofHypHom_perm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) :
    fiberLabeledList
        (InvolutiveNonCommSetCat.ofHypHom (Hyperoctahedral.inclPerm (n + 1) σ)) i =
      [(σ.symm i, false)] := by
  have h := fiberLabeledList_eq_singleton
    (InvolutiveNonCommSetCat.ofHypHom (Hyperoctahedral.inclPerm (n + 1) σ)) i (σ.symm i)
    (fun j => by
      simp only [InvolutiveNonCommSetCat.ofHypHom_toFun, Hyperoctahedral.equivSignedPerm_perm,
        Hyperoctahedral.right_inclPerm]
      exact (σ.eq_symm_apply).symm)
  simpa [InvolutiveNonCommSetCat.ofHypHom_sign, Hyperoctahedral.equivSignedPerm_sign,
    Hyperoctahedral.left_inclPerm] using h

private lemma fiberLabeledList_ofSimplexHom_σ_eq {m : ℕ} (i : Fin (m + 1)) :
    fiberLabeledList
        (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ i)) i =
      [(i.castSucc, false), (i.succ, false)] := by
  have hlt : (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ i)).lt
      i.castSucc i.succ := by
    simp only [InvolutiveNonCommSetCat.ofSimplexHom_lt]
    change Fin.predAbove i i.castSucc = Fin.predAbove i i.succ ∧ i.castSucc < i.succ
    refine ⟨?_, Fin.castSucc_lt_succ⟩
    rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
  have hiff (x : Fin (m + 2)) :
      (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ i)).toFun x = i ↔
        x = i.castSucc ∨ x = i.succ := by
    simp only [InvolutiveNonCommSetCat.ofSimplexHom_toFun]
    change Fin.predAbove i x = i ↔ x = i.castSucc ∨ x = i.succ
    constructor
    · intro hx
      by_cases hle : x ≤ i.castSucc
      · rw [Fin.predAbove_of_le_castSucc i x hle] at hx
        exact Or.inl (Fin.ext (by
          have := congrArg Fin.val hx
          simpa using this))
      · have hgt : i.castSucc < x := lt_of_not_ge hle
        rw [Fin.predAbove_of_castSucc_lt i x hgt] at hx
        have hxv := congrArg Fin.val hx
        simp only [Fin.val_pred] at hxv
        have hltv : i.val < x.val := hgt
        exact Or.inr (Fin.ext (by simp; omega))
    · rintro (rfl | rfl)
      · exact Fin.predAbove_castSucc_self i
      · exact Fin.predAbove_succ_self i
  simpa [InvolutiveNonCommSetCat.ofSimplexHom_sign] using
    fiberLabeledList_eq_pair
      (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ i)) i i.castSucc i.succ hlt hiff

private lemma fiberLabeledList_ofSimplexHom_σ_lt {m : ℕ} {i r : Fin (m + 1)} (hri : r < i) :
    fiberLabeledList
        (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ i)) r =
      [(r.castSucc, false)] := by
  have hiff (x : Fin (m + 2)) :
      (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ i)).toFun x = r ↔
        x = r.castSucc := by
    simp only [InvolutiveNonCommSetCat.ofSimplexHom_toFun]
    change Fin.predAbove i x = r ↔ x = r.castSucc
    constructor
    · intro hx
      by_cases hle : x ≤ i.castSucc
      · rw [Fin.predAbove_of_le_castSucc i x hle] at hx
        exact Fin.ext (by simpa using congrArg Fin.val hx)
      · have hgt : i.castSucc < x := lt_of_not_ge hle
        rw [Fin.predAbove_of_castSucc_lt i x hgt] at hx
        have hxv := congrArg Fin.val hx
        simp only [Fin.val_pred] at hxv
        have hlt1 : i.val < x.val := hgt
        have hlt2 : r.val < i.val := hri
        omega
    · rintro rfl
      have hle : r.castSucc ≤ i.castSucc := Fin.castSucc_le_castSucc_iff.mpr hri.le
      rw [Fin.predAbove_of_le_castSucc i r.castSucc hle]
      exact Fin.ext rfl
  simpa [InvolutiveNonCommSetCat.ofSimplexHom_sign] using
    fiberLabeledList_eq_singleton
      (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ i)) r r.castSucc hiff

private lemma fiberLabeledList_ofSimplexHom_σ_gt {m : ℕ} {i r : Fin (m + 1)} (hir : i < r) :
    fiberLabeledList
        (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ i)) r =
      [(r.succ, false)] := by
  have hiff (x : Fin (m + 2)) :
      (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ i)).toFun x = r ↔
        x = r.succ := by
    simp only [InvolutiveNonCommSetCat.ofSimplexHom_toFun]
    change Fin.predAbove i x = r ↔ x = r.succ
    constructor
    · intro hx
      by_cases hle : x ≤ i.castSucc
      · rw [Fin.predAbove_of_le_castSucc i x hle] at hx
        have hxv := congrArg Fin.val hx
        simp only [Fin.coe_castPred] at hxv
        have h1 : x.val ≤ i.val := hle
        have h2 : i.val < r.val := hir
        omega
      · have hgt : i.castSucc < x := lt_of_not_ge hle
        rw [Fin.predAbove_of_castSucc_lt i x hgt] at hx
        have hxv := congrArg Fin.val hx
        simp only [Fin.val_pred] at hxv
        have h1 : i.val < x.val := hgt
        exact Fin.ext (by simp; omega)
    · rintro rfl
      have hgt : i.castSucc < r.succ := Fin.lt_def.mpr (by
        simp only [Fin.val_castSucc, Fin.val_succ]; have : i.val < r.val := hir; omega)
      rw [Fin.predAbove_of_castSucc_lt i r.succ hgt]
      exact Fin.ext (by simp)
  simpa [InvolutiveNonCommSetCat.ofSimplexHom_sign] using
    fiberLabeledList_eq_singleton
      (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ i)) r r.succ hiff

private lemma fiberLabeledList_ofSimplexHom_δ_eq {m : ℕ} (j : Fin (m + 2)) :
    fiberLabeledList
        (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.δ j)) j = [] :=
  fiberLabeledList_eq_nil (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.δ j)) j
    (fun x => by
      simp only [InvolutiveNonCommSetCat.ofSimplexHom_toFun]
      exact Fin.succAbove_ne j x)

private lemma fiberLabeledList_ofSimplexHom_δ_of_eq {m : ℕ} (j : Fin (m + 2))
    (x₀ : Fin (m + 1)) (r : Fin (m + 2)) (hx₀ : Fin.succAbove j x₀ = r) :
    fiberLabeledList
        (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.δ j)) r = [(x₀, false)] := by
  have hiff (x : Fin (m + 1)) :
      (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.δ j)).toFun x = r ↔ x = x₀ := by
    simp only [InvolutiveNonCommSetCat.ofSimplexHom_toFun]
    change Fin.succAbove j x = r ↔ x = x₀
    rw [← hx₀]
    exact (Fin.succAbove_right_injective (p := j)).eq_iff
  simpa [InvolutiveNonCommSetCat.ofSimplexHom_sign] using
    fiberLabeledList_eq_singleton
      (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.δ j)) r x₀ hiff

end FiberHelpers

/-! ### 2. The Reflexive Bar Bridge `i ⋙ R(A, M) ≅ L(A, M)` (Corollary 10.2) -/

section ReflexiveBridge

universe w

private lemma dihedralToIFas_of_reflect_false {n m : ℕ}
    (d : DihedralCategory.mk n ⟶ DihedralCategory.mk m) (hr : d.reflect = false) :
    dihedralToIFas.map d =
      InvolutiveNonCommSetCat.ofHypHom
          (Hyperoctahedral.inclPerm (n + 1)
            (cycleSubPerm n (CyclicCategory.cyclicShift d.cyclic))) ≫
        InvolutiveNonCommSetCat.ofSimplexHom (CyclicCategory.simplexPart d.cyclic) := by
  change (if d.reflect then InvolutiveNonCommSetCat.ofHypHom _ else 𝟙 _) ≫ _ = _
  rw [hr]
  simp only [Bool.false_eq_true, ↓reduceIte, Category.id_comp]

private lemma dihedralToIFas_ofSimplexHom {a b : SimplexCategory} (φ : a ⟶ b) :
    dihedralToIFas.map (DihedralCategory.ofSimplexHom φ) =
      InvolutiveNonCommSetCat.ofSimplexHom φ := by
  have hsh : CyclicCategory.cyclicShift (CyclicCategory.ofSimplexHom φ) = 0 := by
    have h := CyclicCategory.cyclicShift_τZMod_comp_toCyclic (0 : ZMod (a.len + 1)) φ
    simpa [CyclicCategory.toCyclic_map_def] using h
  have hsp : CyclicCategory.simplexPart (CyclicCategory.ofSimplexHom φ) = φ := by
    have h := CyclicCategory.simplexPart_τZMod_comp_toCyclic (0 : ZMod (a.len + 1)) φ
    simpa [CyclicCategory.toCyclic_map_def] using h
  rw [dihedralToIFas_of_reflect_false _ (DihedralCategory.ofSimplexHom_reflect φ),
    DihedralCategory.ofSimplexHom_cyclic, hsh, hsp]
  apply InvolutiveNonCommSetCat.hom_ext
  · funext j; simp
  · ext j; simp
  · intro j₁ j₂; simp

private lemma reflexiveOpToBasedIFas_map_val_eq {n m : ℕ}
    (f : ReflexiveCategory.mk m ⟶ ReflexiveCategory.mk n)
    (d : DihedralCategory.mk m ⟶ DihedralCategory.mk n)
    (hr : d.reflect = f.reflect)
    (hc : d.cyclic = CyclicCategory.ofSimplexHom f.simplex) :
    (reflexiveOpToBasedIFas.map f.op).val =
      dihedralToIFas.map (DihedralCategory.dualHom d) := by
  have hd : d = ⟨f.reflect, CyclicCategory.ofSimplexHom f.simplex⟩ :=
    DihedralCategory.hom_ext hr hc
  rw [hd]
  rfl

private lemma reflexiveOpToBasedIFas_map_δ_eq {n : ℕ} (j : Fin (n + 2)) :
    (reflexiveOpToBasedIFas.map (ReflexiveCategory.δ j).op).val =
      dihedralToIFas.map (DihedralCategory.dualHom (DihedralCategory.δ j)) := by
  apply reflexiveOpToBasedIFas_map_val_eq
  · rw [DihedralCategory.δ_reflect, ← ReflexiveCategory.toReflexive_map_δ j,
      ReflexiveCategory.toReflexive_map_def, ReflexiveCategory.ofSimplexHom_reflect]
  · rw [DihedralCategory.δ_cyclic, ← ReflexiveCategory.toReflexive_map_δ j,
      ReflexiveCategory.toReflexive_map_def, ReflexiveCategory.ofSimplexHom_simplex,
      ← CyclicCategory.toCyclic_map_δ j, CyclicCategory.toCyclic_map_def]

private lemma reflexiveOpToBasedIFas_map_σ_eq {n : ℕ} (j : Fin (n + 1)) :
    (reflexiveOpToBasedIFas.map (ReflexiveCategory.σ j).op).val =
      dihedralToIFas.map (DihedralCategory.dualHom (DihedralCategory.σ j)) := by
  apply reflexiveOpToBasedIFas_map_val_eq
  · rw [DihedralCategory.σ_reflect, ← ReflexiveCategory.toReflexive_map_σ j,
      ReflexiveCategory.toReflexive_map_def, ReflexiveCategory.ofSimplexHom_reflect]
  · rw [DihedralCategory.σ_cyclic, ← ReflexiveCategory.toReflexive_map_σ j,
      ReflexiveCategory.toReflexive_map_def, ReflexiveCategory.ofSimplexHom_simplex,
      ← CyclicCategory.toCyclic_map_σ j, CyclicCategory.toCyclic_map_def]

private lemma dihedral_δ_eq {n : ℕ} (j : Fin (n + 2)) :
    DihedralCategory.δ j = DihedralCategory.ofSimplexHom (SimplexCategory.δ j) := by
  apply DihedralCategory.hom_ext
  · rw [DihedralCategory.δ_reflect, DihedralCategory.ofSimplexHom_reflect]
  · rw [DihedralCategory.δ_cyclic, DihedralCategory.ofSimplexHom_cyclic,
      ← CyclicCategory.toCyclic_map_δ j, CyclicCategory.toCyclic_map_def]

private lemma dihedral_σ_eq {n : ℕ} (i : Fin (n + 1)) :
    DihedralCategory.σ i = DihedralCategory.ofSimplexHom (SimplexCategory.σ i) := by
  apply DihedralCategory.hom_ext
  · rw [DihedralCategory.σ_reflect, DihedralCategory.ofSimplexHom_reflect]
  · rw [DihedralCategory.σ_cyclic, DihedralCategory.ofSimplexHom_cyclic,
      ← CyclicCategory.toCyclic_map_σ i, CyclicCategory.toCyclic_map_def]

private lemma reflexiveOpToBasedIFas_map_δ_castSucc {n : ℕ} (i : Fin (n + 1)) :
    (reflexiveOpToBasedIFas.map (ReflexiveCategory.δ i.castSucc).op).val =
      InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ i) := by
  rw [reflexiveOpToBasedIFas_map_δ_eq, DihedralCategory.dualHom_δ_castSucc, dihedral_σ_eq]
  exact dihedralToIFas_ofSimplexHom (SimplexCategory.σ i)

private lemma reflexiveOpToBasedIFas_map_δ_last (n : ℕ) :
    (reflexiveOpToBasedIFas.map (ReflexiveCategory.δ (Fin.last (n + 1))).op).val =
      InvolutiveNonCommSetCat.ofHypHom
          (Hyperoctahedral.inclPerm (n + 2) (cycleSubPerm (n + 1) (-1))) ≫
        InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ (0 : Fin (n + 1))) := by
  rw [reflexiveOpToBasedIFas_map_δ_eq, DihedralCategory.dualHom_δ_last, dihedralToIFas.map_comp,
    dihedral_σ_eq]
  have hσ : dihedralToIFas.map
      (DihedralCategory.ofSimplexHom (SimplexCategory.σ (0 : Fin (n + 1)))) =
      InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ (0 : Fin (n + 1))) :=
    dihedralToIFas_ofSimplexHom (SimplexCategory.σ (0 : Fin (n + 1)))
  have hτ : dihedralToIFas.map (DihedralCategory.τ (n + 1)).inv =
      InvolutiveNonCommSetCat.ofHypHom
        (Hyperoctahedral.inclPerm (n + 2) (cycleSubPerm (n + 1) (-1))) := by
    rw [dihedralToIFas_of_reflect_false _ (DihedralCategory.τ_inv_reflect (n + 1)),
      DihedralCategory.τ_inv_cyclic]
    have hcyc : (CyclicCategory.τ (n + 1)).inv =
        (CyclicCategory.τZMod (n + 1) (-1)).hom ≫ CyclicCategory.ofSimplexHom (𝟙 ⦋n + 1⦌) := by
      rw [CyclicCategory.ofSimplexHom_id, Category.comp_id, ← CyclicCategory.τZMod_one]
      change (CyclicCategory.τZMod (n + 1) 1).symm.hom = _; rw [CyclicCategory.τZMod_symm]
    have hsh : CyclicCategory.cyclicShift (CyclicCategory.τ (n + 1)).inv = -1 := by
      rw [hcyc]
      have h := CyclicCategory.cyclicShift_τZMod_comp_toCyclic (-1 : ZMod (n + 2)) (𝟙 ⦋n + 1⦌)
      simpa [CyclicCategory.toCyclic_map_def] using h
    have hsp : CyclicCategory.simplexPart (CyclicCategory.τ (n + 1)).inv = 𝟙 ⦋n + 1⦌ := by
      rw [hcyc]
      have h := CyclicCategory.simplexPart_τZMod_comp_toCyclic (-1 : ZMod (n + 2)) (𝟙 ⦋n + 1⦌)
      simpa [CyclicCategory.toCyclic_map_def] using h
    rw [hsh, hsp]
    apply InvolutiveNonCommSetCat.hom_ext
    · funext j; simp
    · funext j; simp
    · intro _ _; simp
  rw [hτ, hσ]
  rfl

private lemma reflexiveOpToBasedIFas_map_σ {n : ℕ} (j : Fin (n + 1)) :
    (reflexiveOpToBasedIFas.map (ReflexiveCategory.σ j).op).val =
      InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.δ j.succ) := by
  rw [reflexiveOpToBasedIFas_map_σ_eq, DihedralCategory.dualHom_σ, dihedral_δ_eq]
  exact dihedralToIFas_ofSimplexHom (SimplexCategory.δ j.succ)

private lemma tensor_pi_hom_ext'' {k M A P : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    [Ring A] [Algebra k A] [AddCommGroup P] [Module k P] {n : ℕ}
    {f g : (M ⊗[k] (⨂[k] (_ : Fin n), A)) →ₗ[k] P}
    (h : ∀ (m : M) (a : Fin n → A), f (m ⊗ₜ[k] (⨂ₜ[k] i, a i)) = g (m ⊗ₜ[k] (⨂ₜ[k] i, a i))) :
    f = g := by
  apply TensorProduct.ext'; intro m x
  change (f.comp (TensorProduct.mk k M _ m)) x = (g.comp (TensorProduct.mk k M _ m)) x
  refine LinearMap.congr_fun (PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)) x
  exact h m a

private lemma evalFiberM_singleton_false {A M : Type*} [Ring A] [StarRing A] [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M] [StarAddMonoid M] {n : ℕ} (m : M) (a : Fin n → A) :
    evalFiberM m a [(0, false)] = m := by
  change (1 : A) • (MulOpposite.op (1 : A) • m) = m
  rw [MulOpposite.op_one, one_smul, one_smul]

private lemma evalFiberM_singleton_true {A M : Type*} [Ring A] [StarRing A] [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M] [StarAddMonoid M] {n : ℕ} (m : M) (a : Fin n → A) :
    evalFiberM m a [(0, true)] = star m := by
  change (1 : A) • (MulOpposite.op (1 : A) • star m) = star m
  rw [MulOpposite.op_one, one_smul, one_smul]

private lemma signedListProd_toTail_singleton_false {A : Type*} [Ring A] [StarRing A] {n : ℕ}
    (a : Fin n → A) (j : Fin n) :
    signedListProd a (toTailList [(j.succ, false)]) = a j := by
  change ((([(j.succ, false)].filterMap fun p =>
      if h : p.1 = 0 then none else some (p.1.pred h, p.2)).map
    fun p => if p.2 then star (a p.1) else a p.1).prod) = a j
  simp [Fin.succ_ne_zero]

private lemma signedListProd_toTail_singleton_true {A : Type*} [Ring A] [StarRing A] {n : ℕ}
    (a : Fin n → A) (j : Fin n) :
    signedListProd a (toTailList [(j.succ, true)]) = star (a j) := by
  change ((([(j.succ, true)].filterMap fun p =>
      if h : p.1 = 0 then none else some (p.1.pred h, p.2)).map
    fun p => if p.2 then star (a p.1) else a p.1).prod) = star (a j)
  simp [Fin.succ_ne_zero]

private lemma signedListProd_toTail_pair_false {A : Type*} [Ring A] [StarRing A] {n : ℕ}
    (a : Fin n → A) (j₁ j₂ : Fin n) :
    signedListProd a (toTailList [(j₁.succ, false), (j₂.succ, false)]) = a j₁ * a j₂ := by
  change ((([(j₁.succ, false), (j₂.succ, false)].filterMap fun p =>
      if h : p.1 = 0 then none else some (p.1.pred h, p.2)).map
    fun p => if p.2 then star (a p.1) else a p.1).prod) = a j₁ * a j₂
  simp [Fin.succ_ne_zero]

private lemma evalFiberM_pair_zero_one {A M : Type*} [Ring A] [StarRing A] [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M] [StarAddMonoid M] {n : ℕ} (m : M) (a : Fin (n + 1) → A) :
    evalFiberM m a [(0, false), (1, false)] = MulOpposite.op (a 0) • m := by
  change (1 : A) • (MulOpposite.op (signedListProd a (toTailList [((0 : Fin (n + 1)).succ,
      false)])) • m) = MulOpposite.op (a 0) • m
  rw [signedListProd_toTail_singleton_false, one_smul]

private lemma evalFiberM_pair_last_zero {A M : Type*} [Ring A] [StarRing A] [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M] [StarAddMonoid M] {n : ℕ} (m : M) (a : Fin (n + 1) → A) :
    evalFiberM m a [((Fin.last n).succ, false), (0, false)] = a (Fin.last n) • m := by
  have hsp : splitOnZero [((Fin.last n).succ, false), (0, false)] =
      ([((Fin.last n).succ, false)], false, []) := by
    change (if (Fin.last n).succ = (0 : Fin (n + 2)) then ([], false, [(0, false)])
      else ([((Fin.last n).succ, false)], false, [])) = _
    simp
  change signedListProd a (toTailList (splitOnZero _).1) •
      (MulOpposite.op (signedListProd a (toTailList (splitOnZero _).2.2)) •
        (if (splitOnZero _).2.1 then star m else m)) = a (Fin.last n) • m
  rw [hsp]
  change signedListProd a (toTailList [((Fin.last n).succ, false)]) •
      (MulOpposite.op (1 : A) • m) = a (Fin.last n) • m
  rw [signedListProd_toTail_singleton_false, MulOpposite.op_one, one_smul]

private noncomputable def reflBarLinearMap (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [StarAddMonoid M] [InvolutiveBimodule A M] {m n : ℕ}
    (f : ReflexiveCategory.mk m ⟶ ReflexiveCategory.mk n) :
    (M ⊗[k] (⨂[k] (_ : Fin n), A)) →ₗ[k] (M ⊗[k] (⨂[k] (_ : Fin m), A)) :=
  ((reflexiveBar k A M).map (reflexiveOpToBasedIFas.map f.op)).hom

private lemma reflBarLinearMap_id (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [StarAddMonoid M] [InvolutiveBimodule A M] (m : ℕ) :
    reflBarLinearMap k A M (𝟙 (ReflexiveCategory.mk m)) = LinearMap.id := by
  dsimp only [reflBarLinearMap]
  rw [op_id, reflexiveOpToBasedIFas.map_id, (reflexiveBar k A M).map_id]
  rfl

private lemma reflBarLinearMap_comp (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [StarAddMonoid M] [InvolutiveBimodule A M] {x y z : ℕ}
    (g : ReflexiveCategory.mk z ⟶ ReflexiveCategory.mk y)
    (f : ReflexiveCategory.mk y ⟶ ReflexiveCategory.mk x) :
    reflBarLinearMap k A M (g ≫ f) =
      (reflBarLinearMap k A M g).comp (reflBarLinearMap k A M f) := by
  dsimp only [reflBarLinearMap]
  rw [op_comp, reflexiveOpToBasedIFas.map_comp, (reflexiveBar k A M).map_comp, ModuleCat.hom_comp]
  rfl

private lemma reflBarLinearMap_tprod {k A M : Type w} [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [StarAddMonoid M] [InvolutiveBimodule A M] {m n : ℕ}
    {f : ReflexiveCategory.mk m ⟶ ReflexiveCategory.mk n}
    (g : InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m)
    (hg : (reflexiveOpToBasedIFas.map f.op).val = g) (m₀ : M) (a : Fin n → A) :
    reflBarLinearMap k A M f (m₀ ⊗ₜ[k] (⨂ₜ[k] i, a i)) =
      evalFiberM m₀ a (fiberLabeledList g 0) ⊗ₜ[k]
        (⨂ₜ[k] i : Fin m, signedListProd a (toTailList (fiberLabeledList g i.succ))) := by
  dsimp only [reflBarLinearMap]
  let f' : BasedInvolutiveNonCommSetCat.mk n ⟶ BasedInvolutiveNonCommSetCat.mk m :=
    { val := g, zero_eq := hg ▸ (reflexiveOpToBasedIFas.map f.op).zero_eq }
  have hf : (reflexiveOpToBasedIFas.map f.op :
      BasedInvolutiveNonCommSetCat.mk n ⟶ BasedInvolutiveNonCommSetCat.mk m) = f' :=
    BasedInvolutiveNonCommSetCat.Hom.ext hg
  have hmap : ((reflexiveBar k A M).map (reflexiveOpToBasedIFas.map f.op)).hom =
      ((reflexiveBar k A M).map f').hom :=
    congrArg (fun u : BasedInvolutiveNonCommSetCat.mk n ⟶ BasedInvolutiveNonCommSetCat.mk m =>
      ((reflexiveBar k A M).map u).hom) hf
  rw [hmap]
  exact reflexiveBar_map_tmul k A M f' m₀ a

private lemma fin_insertNth_const_below {A : Type*} {n : ℕ} (j : Fin (n + 1)) (c : A)
    (a : Fin n → A) {i : Fin (n + 1)} (hlt : i < j) :
    j.insertNth (α := fun _ => A) c a i = a (i.castPred (Fin.ne_last_of_lt hlt)) := by
  simp [Fin.insertNth_apply_below hlt]

private lemma fin_insertNth_const_above {A : Type*} {n : ℕ} (j : Fin (n + 1)) (c : A)
    (a : Fin n → A) {i : Fin (n + 1)} (hgt : j < i) :
    j.insertNth (α := fun _ => A) c a i = a (i.pred (Fin.ne_zero_of_lt hgt)) := by
  simp [Fin.insertNth_apply_above hgt]

private lemma reflexiveBar_comp_ofSimplex (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [StarAddMonoid M] [InvolutiveBimodule A M] {a b : SimplexCategory} (φ : a ⟶ b) :
    reflBarLinearMap k A M (ReflexiveCategory.ofSimplexHom φ) = lodaySimplicialHom k A M φ := by
  refine simplex_hom_induction
    (fun {x y} ψ =>
      reflBarLinearMap k A M (ReflexiveCategory.ofSimplexHom ψ) = lodaySimplicialHom k A M ψ)
    (fun n => by
      have hidL : lodaySimplicialHom k A M (𝟙 ⦋n⦌) = LinearMap.id :=
        congrArg ModuleCat.Hom.hom ((lodaySimplicial k A M).map_id (op ⦋n⦌))
      rw [ReflexiveCategory.ofSimplexHom_id, reflBarLinearMap_id, hidL])
    (fun n j => by
      apply tensor_pi_hom_ext'' (n := n + 1); intro m x
      have hlod : lodaySimplicialHom k A M (SimplexCategory.δ j) (m ⊗ₜ[k] (⨂ₜ[k] i, x i)) =
          (lodaySimplicial k A M).map (SimplexCategory.δ j).op (m ⊗ₜ[k] (⨂ₜ[k] i, x i)) := rfl
      have hval : (reflexiveOpToBasedIFas.map
          (ReflexiveCategory.ofSimplexHom (SimplexCategory.δ j)).op).val =
          (reflexiveOpToBasedIFas.map (ReflexiveCategory.δ j).op).val := by
        have h1 := reflexiveOpToBasedIFas_map_val_eq
          (ReflexiveCategory.ofSimplexHom (SimplexCategory.δ j)) (DihedralCategory.δ j)
          ((DihedralCategory.δ_reflect j).trans (ReflexiveCategory.ofSimplexHom_reflect _).symm)
          ((DihedralCategory.δ_cyclic j).trans (by
            rw [ReflexiveCategory.ofSimplexHom_simplex, ← CyclicCategory.toCyclic_map_δ,
              CyclicCategory.toCyclic_map_def]))
        have h2 := reflexiveOpToBasedIFas_map_δ_eq j
        simpa only [SimplexCategory.len_mk] using h1.trans h2.symm
      rw [hlod]
      cases j using Fin.lastCases with
      | last =>
        rw [lodaySimplicial_δ_last,
          reflBarLinearMap_tprod _ (hval.trans (reflexiveOpToBasedIFas_map_δ_last n))]
        let u₁ : InvolutiveNonCommSetCat.mk (n + 1) ⟶ InvolutiveNonCommSetCat.mk (n + 1) :=
          InvolutiveNonCommSetCat.ofHypHom
            (Hyperoctahedral.inclPerm (n + 2) (cycleSubPerm (n + 1) (-1)))
        let u₂ : InvolutiveNonCommSetCat.mk (n + 1) ⟶ InvolutiveNonCommSetCat.mk n :=
          InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ (0 : Fin (n + 1)))
        have hperm_symm (y : Fin (n + 2)) :
            (cycleSubPerm (n + 1) (-1)).symm y = y - 1 := by
          rw [Equiv.symm_apply_eq, cycleSubPerm_apply, finOfZMod_neg, sub_neg_eq_add]
          have h1 : finOfZMod (n + 1) (1 : ZMod (n + 2)) = 1 := by
            apply Fin.ext; rw [finOfZMod_val]; exact @ZMod.val_one (n + 2) ⟨by omega⟩
          rw [h1, sub_add_cancel]
        have hu1 (y : Fin (n + 2)) : fiberLabeledList u₁ y = [(y - 1, false)] := by
          rw [fiberLabeledList_ofHypHom_perm, hperm_symm]
        have h0_sub : (0 : Fin (n + 2)) - 1 = (Fin.last n).succ := by
          apply Fin.ext
          have h1 : (1 : Fin (n + 2)).val = 1 := by simp
          rw [Fin.val_sub, h1, Fin.val_zero, Fin.val_succ, Fin.val_last,
            show n + 2 - 1 + 0 = n + 1 by omega, Nat.mod_eq_of_lt (by omega)]
        have hf0 : fiberLabeledList (u₁ ≫ u₂) 0 = [((Fin.last n).succ, false), (0, false)] := by
          rw [fiberLabeledList_comp, fiberLabeledList_ofSimplexHom_σ_eq (0 : Fin (n + 1))]
          simp [c2FiberAct_false, hu1, h0_sub]
        have hev : evalFiberM m x (fiberLabeledList (u₁ ≫ u₂) 0) = x (Fin.last n) • m := by
          rw [hf0, evalFiberM_pair_last_zero]
        have htail : (fun i : Fin n =>
            signedListProd x (toTailList (fiberLabeledList (u₁ ≫ u₂) i.succ))) =
            fun i : Fin n => x i.castSucc := by
          ext i
          rw [fiberLabeledList_comp, fiberLabeledList_ofSimplexHom_σ_gt (Fin.succ_pos i)]
          have his : (i.succ.succ : Fin (n + 2)) - 1 = i.castSucc.succ := by
            apply Fin.ext
            have h1 : (1 : Fin (n + 2)).val = 1 := by simp
            have hi : i.val < n := i.isLt
            rw [Fin.val_sub, h1]
            simp only [Fin.val_succ, Fin.val_castSucc]
            rw [show n + 2 - 1 + (i.val + 1 + 1) = (n + 2) + (i.val + 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, c2FiberAct_false,
            hu1, his]
          exact signedListProd_toTail_singleton_false x i.castSucc
        rw [hev, htail]
      | cast j' =>
        rw [reflBarLinearMap_tprod _ (hval.trans (reflexiveOpToBasedIFas_map_δ_castSucc j'))]
        cases j' using Fin.cases with
        | zero =>
          rw [Fin.castSucc_zero, lodaySimplicial_δ_zero]
          have hf0 : fiberLabeledList
              (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ (0 : Fin (n + 1)))) 0 =
              [(0, false), (1, false)] :=
            fiberLabeledList_ofSimplexHom_σ_eq (0 : Fin (n + 1))
          have hev : evalFiberM m x (fiberLabeledList
              (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ (0 : Fin (n + 1)))) 0) =
              MulOpposite.op (x 0) • m := by
            rw [hf0, evalFiberM_pair_zero_one]
          have htail : (fun i : Fin n => signedListProd x (toTailList (fiberLabeledList
              (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ (0 : Fin (n + 1))))
              i.succ))) = fun i : Fin n => x i.succ := by
            ext i
            rw [fiberLabeledList_ofSimplexHom_σ_gt (Fin.succ_pos i)]
            exact signedListProd_toTail_singleton_false x i.succ
          rw [hev, htail]
        | succ i₀ =>
          rw [lodaySimplicial_δ_middle]
          have hf0 : fiberLabeledList
              (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ i₀.succ)) 0 =
              [(0, false)] :=
            fiberLabeledList_ofSimplexHom_σ_lt (Fin.succ_pos i₀)
          have hev : evalFiberM m x (fiberLabeledList
              (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ i₀.succ)) 0) = m := by
            rw [hf0, evalFiberM_singleton_false]
          have htail : (fun j : Fin n => signedListProd x (toTailList (fiberLabeledList
              (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ i₀.succ)) j.succ))) =
              fun j : Fin n =>
                if j = i₀ then x i₀.castSucc * x i₀.succ
                else if j < i₀ then x j.castSucc else x j.succ := by
            ext j
            rcases lt_trichotomy j i₀ with hlt | rfl | hgt
            · simp only [hlt.ne, ↓reduceIte, hlt]
              rw [fiberLabeledList_ofSimplexHom_σ_lt (Fin.succ_lt_succ_iff.mpr hlt)]
              exact signedListProd_toTail_singleton_false x j.castSucc
            · simp only [↓reduceIte]
              rw [fiberLabeledList_ofSimplexHom_σ_eq j.succ]
              exact signedListProd_toTail_pair_false x j.castSucc j.succ
            · simp only [hgt.ne', ↓reduceIte, not_lt_of_gt hgt]
              rw [fiberLabeledList_ofSimplexHom_σ_gt (Fin.succ_lt_succ_iff.mpr hgt)]
              exact signedListProd_toTail_singleton_false x j.succ
          rw [hev, htail])
    (fun n j => by
      apply tensor_pi_hom_ext'' (n := n); intro m x
      have hlod : lodaySimplicialHom k A M (SimplexCategory.σ j) (m ⊗ₜ[k] (⨂ₜ[k] i, x i)) =
          (lodaySimplicial k A M).map (SimplexCategory.σ j).op (m ⊗ₜ[k] (⨂ₜ[k] i, x i)) := rfl
      have hval : (reflexiveOpToBasedIFas.map
          (ReflexiveCategory.ofSimplexHom (SimplexCategory.σ j)).op).val =
          (reflexiveOpToBasedIFas.map (ReflexiveCategory.σ j).op).val := by
        have h1 := reflexiveOpToBasedIFas_map_val_eq
          (ReflexiveCategory.ofSimplexHom (SimplexCategory.σ j)) (DihedralCategory.σ j)
          ((DihedralCategory.σ_reflect j).trans (ReflexiveCategory.ofSimplexHom_reflect _).symm)
          ((DihedralCategory.σ_cyclic j).trans (by
            rw [ReflexiveCategory.ofSimplexHom_simplex, ← CyclicCategory.toCyclic_map_σ,
              CyclicCategory.toCyclic_map_def]))
        have h2 := reflexiveOpToBasedIFas_map_σ_eq j
        simpa only [SimplexCategory.len_mk] using h1.trans h2.symm
      rw [hlod, lodaySimplicial_σ,
        reflBarLinearMap_tprod _ (hval.trans (reflexiveOpToBasedIFas_map_σ j))]
      have hf0 : fiberLabeledList
          (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.δ j.succ)) 0 = [(0, false)] := by
        refine fiberLabeledList_ofSimplexHom_δ_of_eq j.succ 0 0 ?_
        exact Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)
      have hev : evalFiberM m x (fiberLabeledList
          (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.δ j.succ)) 0) = m := by
        rw [hf0, evalFiberM_singleton_false]
      have htail : (fun i : Fin (n + 1) => signedListProd x (toTailList (fiberLabeledList
          (InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.δ j.succ)) i.succ))) =
          fun i : Fin (n + 1) => j.insertNth (α := fun _ => A) (1 : A) x i := by
        ext i
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · rw [fin_insertNth_const_below j (1 : A) x hlt]
          have hlt' : (i.castPred (Fin.ne_last_of_lt hlt)).succ.castSucc < j.succ :=
            Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ, Fin.coe_castPred]; omega)
          have hsuc : Fin.succAbove j.succ (i.castPred (Fin.ne_last_of_lt hlt)).succ = i.succ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt']; simp
          rw [fiberLabeledList_ofSimplexHom_δ_of_eq j.succ _ _ hsuc]
          exact signedListProd_toTail_singleton_false x (i.castPred (Fin.ne_last_of_lt hlt))
        · rw [Fin.insertNth_apply_same, fiberLabeledList_ofSimplexHom_δ_eq i.succ]
          rfl
        · rw [fin_insertNth_const_above j (1 : A) x hgt]
          have hle' : j.succ ≤ i.castSucc :=
            Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
          have hsuc : Fin.succAbove j.succ i = i.succ := Fin.succAbove_of_le_castSucc _ _ hle'
          have hne0 : i ≠ 0 := Fin.ne_zero_of_lt hgt
          rw [fiberLabeledList_ofSimplexHom_δ_of_eq j.succ i i.succ hsuc]
          conv_lhs => rw [← Fin.succ_pred i hne0]
          exact signedListProd_toTail_singleton_false x (i.pred hne0)
      rw [hev, htail])
    (fun {x y z} f g hf hg => by
      have hl : lodaySimplicialHom k A M (f ≫ g) =
          (lodaySimplicialHom k A M f).comp (lodaySimplicialHom k A M g) := by
        have h' := congrArg ModuleCat.Hom.hom ((lodaySimplicial k A M).map_comp g.op f.op)
        rw [ModuleCat.hom_comp] at h'
        exact h'
      rw [ReflexiveCategory.ofSimplexHom_comp, reflBarLinearMap_comp, hl, hf, hg])
    φ

private lemma dunnREval_succ_rev {n : ℕ} (i : Fin n) :
    DihedralCategory.dunnREval n i.rev.succ = i.succ := by
  apply Fin.ext
  have hi : i.val < n := i.isLt
  have hpos : 0 < (i.rev.succ : Fin (n + 1)).val := by simp
  rw [DihedralCategory.dunnREval_of_pos hpos]
  simp only [Fin.val_succ, Fin.val_rev]
  omega

private lemma reflexiveBar_map_refl (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [StarAddMonoid M] [InvolutiveBimodule A M] (n : ℕ) :
    reflBarLinearMap k A M (ReflexiveCategory.refl n).hom = lodayReflHom k A M n := by
  apply tensor_pi_hom_ext'' (n := n); intro m a
  obtain ⟨hfun, hsign, _⟩ := reflexiveOpToBasedIFas_map_refl n
  let u : InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk n :=
    (reflexiveOpToBasedIFas.map (ReflexiveCategory.refl n).hom.op).val
  have hfun' (j : Fin (n + 1)) : u.toFun j = DihedralCategory.dunnREval n j := hfun j
  have hsign' (j : Fin (n + 1)) : u.sign j = true := hsign j
  rw [reflBarLinearMap_tprod u rfl, lodayReflHom_tmul]
  have h0 : fiberLabeledList u 0 = [(0, true)] := by
    have hs := fiberLabeledList_eq_singleton u 0 0 (fun j => by
      rw [hfun' j]
      constructor
      · intro hj; rw [← DihedralCategory.dunnREval_dunnREval n j, hj]; simp
      · rintro rfl; simp)
    rw [hs, hsign' 0]
  have htail : (fun i : Fin n => signedListProd a (toTailList (fiberLabeledList u i.succ))) =
      fun i : Fin n => star (a i.rev) := by
    ext i
    have hs := fiberLabeledList_eq_singleton u i.succ i.rev.succ (fun j => by
      rw [hfun' j]
      constructor
      · intro hj
        rw [← DihedralCategory.dunnREval_dunnREval n j, hj, ← dunnREval_succ_rev i,
          DihedralCategory.dunnREval_dunnREval]
      · rintro rfl; exact dunnREval_succ_rev i)
    rw [hs, hsign' i.rev.succ]
    exact signedListProd_toTail_singleton_true a i.rev
  rw [h0, htail, evalFiberM_singleton_true]

private lemma lodayReflexive_map_hom (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [StarAddMonoid M] [InvolutiveBimodule A M] {m n : ℕ}
    (f : ReflexiveCategory.mk m ⟶ ReflexiveCategory.mk n) :
    ((lodayReflexive k A M).map f.op).hom =
      (if f.reflect then lodayReflHom k A M m else LinearMap.id).comp
        (lodaySimplicialHom k A M f.simplex) := rfl

/-- For any involutive `k`-algebra `A` and involutive `A`-bimodule `M`, restricting `R(A, M)`
along `i : ΔRᵒᵖ ⥤ IΓ(as)` yields `L(A, M)`. -/
noncomputable def reflexiveOp_comp_reflexiveBar_iso (k A M : Type w) [CommRing k] [Ring A]
    [Algebra k A] [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M]
    [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M]
    [IsScalarTower k Aᵐᵒᵖ M] [StarAddMonoid M] [InvolutiveBimodule A M] :
    reflexiveOpToBasedIFas ⋙ reflexiveBar k A M ≅ lodayReflexive k A M :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {X Y} f => by
    cases X with | op X => cases Y with | op Y =>
    cases X with | mk n => cases Y with | mk m =>
    apply ModuleCat.hom_ext
    let g : ReflexiveCategory.mk m ⟶ ReflexiveCategory.mk n := f.unop
    change reflBarLinearMap k A M g = ((lodayReflexive k A M).map g.op).hom
    rw [lodayReflexive_map_hom]
    have hg : g = (ReflexiveCategory.reflBool m g.reflect).hom ≫
        ReflexiveCategory.ofSimplexHom g.simplex :=
      ReflexiveCategory.eq_reflBool_comp_toReflexive g
    conv_lhs => rw [hg, reflBarLinearMap_comp, reflexiveBar_comp_ofSimplex]
    cases hε : g.reflect
    · simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.id_comp]
      rw [ReflexiveCategory.reflBool_false, Iso.refl_hom, reflBarLinearMap_id, LinearMap.id_comp]
    · simp only [↓reduceIte]
      have hr : (ReflexiveCategory.reflBool m true).hom = (ReflexiveCategory.refl m).hom := rfl
      rw [hr, reflexiveBar_map_refl]

end ReflexiveBridge

/-! ### 3. The Dihedral Loday Functor `L(A) : ΔDᵒᵖ ⥤ Mod_k` & Bridge (Def 4.5, Cor 9.3) -/

section DihedralLoday

universe w

private noncomputable def permPiTensorHom (k A : Type w) [CommRing k] [Ring A] [Algebra k A]
    {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (⨂[k] (_ : Fin m), A) →ₗ[k] (⨂[k] (_ : Fin m), A) :=
  PiTensorProduct.lift
    { toFun := fun a => ⨂ₜ[k] i : Fin m, a (σ i)
      map_update_add' := fun {dec} a j₀ x y => by
        have hdec : dec = instDecidableEqFin _ := Subsingleton.elim dec _
        subst hdec
        have hup (z : A) : (fun i : Fin m => Function.update a j₀ z (σ i)) =
            Function.update (fun i : Fin m => a (σ i)) (σ.symm j₀) z := by
          ext i; by_cases hi : i = σ.symm j₀
          · subst hi; simp
          · have hne : σ i ≠ j₀ := fun h => hi (σ.eq_symm_apply.mpr h)
            simp [Function.update_of_ne hi, Function.update_of_ne hne]
        rw [hup, hup, hup, (PiTensorProduct.tprod k).map_update_add]
      map_update_smul' := fun {dec} a j₀ c x => by
        have hdec : dec = instDecidableEqFin _ := Subsingleton.elim dec _
        subst hdec
        have hup (z : A) : (fun i : Fin m => Function.update a j₀ z (σ i)) =
            Function.update (fun i : Fin m => a (σ i)) (σ.symm j₀) z := by
          ext i; by_cases hi : i = σ.symm j₀
          · subst hi; simp
          · have hne : σ i ≠ j₀ := fun h => hi (σ.eq_symm_apply.mpr h)
            simp [Function.update_of_ne hi, Function.update_of_ne hne]
        rw [hup, hup, (PiTensorProduct.tprod k).map_update_smul] }

@[simp] private lemma permPiTensorHom_tprod (k A : Type w) [CommRing k] [Ring A] [Algebra k A]
    {m : ℕ} (σ : Equiv.Perm (Fin m)) (a : Fin m → A) :
    permPiTensorHom k A σ (⨂ₜ[k] i, a i) = ⨂ₜ[k] i : Fin m, a (σ i) := by
  dsimp only [permPiTensorHom]; simp

/-- Cyclic permutation operator `t_{n+1}^s` on `A ⊗ A^{\otimes n}`. -/
noncomputable def lodayCycleHom (k A : Type w) [CommRing k] [Ring A] [Algebra k A]
    (n : ℕ) (s : ZMod (n + 1)) :
    (A ⊗[k] (⨂[k] (_ : Fin n), A)) →ₗ[k] (A ⊗[k] (⨂[k] (_ : Fin n), A)) :=
  (tensorConsEquiv k A n).symm.toLinearMap.comp
    ((permPiTensorHom k A (cycleSubPerm n s)).comp (tensorConsEquiv k A n).toLinearMap)

@[simp] theorem lodayCycleHom_tmul (k A : Type w) [CommRing k] [Ring A] [Algebra k A]
    {n : ℕ} (s : ZMod (n + 1)) (a₀ : A) (a : Fin n → A) :
    lodayCycleHom k A n s (a₀ ⊗ₜ[k] (⨂ₜ[k] i, a i)) =
      Fin.cases a₀ a (cycleSubPerm n s 0) ⊗ₜ[k]
        (⨂ₜ[k] i : Fin n, Fin.cases a₀ a (cycleSubPerm n s i.succ)) := by
  dsimp only [lodayCycleHom]
  simp

/-- Underlying `k`-linear map `(A ⊗ A^{\otimes n}) →ₗ[k] (A ⊗ A^{\otimes m})` for `f : mk m ⟶ mk n`
in `DihedralCategory`. -/
noncomputable def lodayDihedralHom (k A : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] {m n : ℕ}
    (f : DihedralCategory.mk m ⟶ DihedralCategory.mk n) :
    (A ⊗[k] (⨂[k] (_ : Fin n), A)) →ₗ[k] (A ⊗[k] (⨂[k] (_ : Fin m), A)) :=
  (if f.reflect then lodayReflHom k A A m else LinearMap.id).comp
    ((lodayCycleHom k A m (CyclicCategory.cyclicShift f.cyclic)).comp
      (lodaySimplicialHom k A A (CyclicCategory.simplexPart f.cyclic)))

private noncomputable def dihedralBarLinearMap (k A : Type w) [CommRing k] [Ring A]
    [Algebra k A] [StarRing A] [InvolutiveAlgebra k A] {m n : ℕ}
    (f : DihedralCategory.mk m ⟶ DihedralCategory.mk n) :
    (⨂[k] (_ : Fin (n + 1)), A) →ₗ[k] (⨂[k] (_ : Fin (m + 1)), A) :=
  ((hyperoctahedralBarIFas k A).map (dihedralOpToIFas.map f.op)).hom

private lemma dihedralBarLinearMap_id (k A : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] (m : ℕ) :
    dihedralBarLinearMap k A (𝟙 (DihedralCategory.mk m)) = LinearMap.id := by
  dsimp only [dihedralBarLinearMap]
  rw [op_id, dihedralOpToIFas.map_id, (hyperoctahedralBarIFas k A).map_id]
  rfl

private lemma dihedralBarLinearMap_comp (k A : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] {x y z : ℕ}
    (g : DihedralCategory.mk z ⟶ DihedralCategory.mk y)
    (f : DihedralCategory.mk y ⟶ DihedralCategory.mk x) :
    dihedralBarLinearMap k A (g ≫ f) =
      (dihedralBarLinearMap k A g).comp (dihedralBarLinearMap k A f) := by
  dsimp only [dihedralBarLinearMap]
  rw [op_comp, dihedralOpToIFas.map_comp, (hyperoctahedralBarIFas k A).map_comp, ModuleCat.hom_comp]
  rfl

private lemma dihedralBarLinearMap_tprod {k A : Type w} [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] {m n : ℕ}
    {f : DihedralCategory.mk m ⟶ DihedralCategory.mk n}
    (g : InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m)
    (hg : (dihedralOpToIFas.map f.op :
      InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m) = g)
    (a : Fin (n + 1) → A) :
    dihedralBarLinearMap k A f (⨂ₜ[k] j, a j) =
      ⨂ₜ[k] i, ((fiberLabeledList g i).map
        fun p => if p.2 then star (a p.1) else a p.1).prod := by
  dsimp only [dihedralBarLinearMap]
  have hmap : ((hyperoctahedralBarIFas k A).map (dihedralOpToIFas.map f.op)).hom =
      ((hyperoctahedralBarIFas k A).map g).hom :=
    congrArg (fun u : InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m =>
      ((hyperoctahedralBarIFas k A).map u).hom) hg
  rw [hmap]
  exact hyperoctahedralBarIFas_map_tprod k A g a

private lemma dihedralOpToIFas_ofSimplexHom {a b : SimplexCategory} (φ : a ⟶ b) :
    (dihedralOpToIFas.map (DihedralCategory.ofSimplexHom φ).op :
        InvolutiveNonCommSetCat.mk b.len ⟶ InvolutiveNonCommSetCat.mk a.len) =
      (reflexiveOpToBasedIFas.map (ReflexiveCategory.ofSimplexHom φ).op).val :=
  rfl

private lemma hyperoctahedralBarIFas_comp_ofSimplex (k A : Type w) [CommRing k] [Ring A]
    [Algebra k A] [StarRing A] [InvolutiveAlgebra k A] {a b : SimplexCategory} (φ : a ⟶ b) :
    (dihedralBarLinearMap k A (DihedralCategory.ofSimplexHom φ)).comp
        (tensorConsEquiv k A b.len).toLinearMap =
      (tensorConsEquiv k A a.len).toLinearMap.comp (lodaySimplicialHom k A A φ) := by
  refine simplex_hom_induction
    (fun {x y} ψ =>
      (dihedralBarLinearMap k A (DihedralCategory.ofSimplexHom ψ)).comp
          (tensorConsEquiv k A y.len).toLinearMap =
        (tensorConsEquiv k A x.len).toLinearMap.comp (lodaySimplicialHom k A A ψ))
    (fun n => by
      have hidL : lodaySimplicialHom k A A (𝟙 ⦋n⦌) = LinearMap.id :=
        congrArg ModuleCat.Hom.hom ((lodaySimplicial k A A).map_id (op ⦋n⦌))
      rw [DihedralCategory.ofSimplexHom_id, dihedralBarLinearMap_id, hidL, LinearMap.id_comp,
        LinearMap.comp_id])
    (fun n j => by
      apply tensor_pi_hom_ext'' (n := n + 1); intro a₀ a
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap, tensorConsEquiv_tmul]
      have hval : (dihedralOpToIFas.map
          (DihedralCategory.ofSimplexHom (SimplexCategory.δ j)).op :
          InvolutiveNonCommSetCat.mk (n + 1) ⟶ InvolutiveNonCommSetCat.mk n) =
          (reflexiveOpToBasedIFas.map (ReflexiveCategory.δ j).op).val := by
        have h0 := dihedralOpToIFas_ofSimplexHom (SimplexCategory.δ j)
        rw [← ReflexiveCategory.toReflexive_map_def, ReflexiveCategory.toReflexive_map_δ] at h0
        simpa only [SimplexCategory.len_mk] using h0
      cases j using Fin.lastCases with
      | last =>
        have hlod : lodaySimplicialHom k A A (SimplexCategory.δ (Fin.last (n + 1)))
            (a₀ ⊗ₜ[k] (⨂ₜ[k] i, a i)) =
            (a (Fin.last n) • a₀) ⊗ₜ[k] (⨂ₜ[k] i : Fin n, a i.castSucc) :=
          lodaySimplicial_δ_last k A A a₀ a
        rw [hlod, tensorConsEquiv_tmul,
          dihedralBarLinearMap_tprod _ (hval.trans (reflexiveOpToBasedIFas_map_δ_last n))]
        let u₁ : InvolutiveNonCommSetCat.mk (n + 1) ⟶ InvolutiveNonCommSetCat.mk (n + 1) :=
          InvolutiveNonCommSetCat.ofHypHom
            (Hyperoctahedral.inclPerm (n + 2) (cycleSubPerm (n + 1) (-1)))
        let u₂ : InvolutiveNonCommSetCat.mk (n + 1) ⟶ InvolutiveNonCommSetCat.mk n :=
          InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.σ (0 : Fin (n + 1)))
        have hperm_symm (y : Fin (n + 2)) : (cycleSubPerm (n + 1) (-1)).symm y = y - 1 := by
          rw [Equiv.symm_apply_eq, cycleSubPerm_apply, finOfZMod_neg, sub_neg_eq_add]
          have h1 : finOfZMod (n + 1) (1 : ZMod (n + 2)) = 1 := by
            apply Fin.ext; rw [finOfZMod_val]; exact @ZMod.val_one (n + 2) ⟨by omega⟩
          rw [h1, sub_add_cancel]
        have hu1 (y : Fin (n + 2)) : fiberLabeledList u₁ y = [(y - 1, false)] := by
          rw [fiberLabeledList_ofHypHom_perm, hperm_symm]
        have h0_sub : (0 : Fin (n + 2)) - 1 = (Fin.last n).succ := by
          apply Fin.ext
          have h1 : (1 : Fin (n + 2)).val = 1 := by simp
          rw [Fin.val_sub, h1, Fin.val_zero, Fin.val_succ, Fin.val_last,
            show n + 2 - 1 + 0 = n + 1 by omega, Nat.mod_eq_of_lt (by omega)]
        congr 1; ext i; cases i using Fin.cases with
        | zero =>
          have hf0 : fiberLabeledList (u₁ ≫ u₂) 0 = [((Fin.last n).succ, false), (0, false)] := by
            rw [fiberLabeledList_comp, fiberLabeledList_ofSimplexHom_σ_eq (0 : Fin (n + 1))]
            simp [c2FiberAct_false, hu1, h0_sub]
          change ((fiberLabeledList (u₁ ≫ u₂) 0).map _).prod = _
          rw [hf0]
          simp only [List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte, List.prod_cons,
            List.prod_nil, mul_one, Fin.cases_zero, Fin.cases_succ, smul_eq_mul]
        | succ r =>
          have his : (r.succ.succ : Fin (n + 2)) - 1 = r.castSucc.succ := by
            apply Fin.ext
            have h1 : (1 : Fin (n + 2)).val = 1 := by simp
            have hi : r.val < n := r.isLt
            rw [Fin.val_sub, h1]
            simp only [Fin.val_succ, Fin.val_castSucc]
            rw [show n + 2 - 1 + (r.val + 1 + 1) = (n + 2) + (r.val + 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hfr : fiberLabeledList (u₁ ≫ u₂) r.succ = [(r.castSucc.succ, false)] := by
            rw [fiberLabeledList_comp, fiberLabeledList_ofSimplexHom_σ_gt (Fin.succ_pos r)]
            simp [c2FiberAct_false, hu1, his]
          change ((fiberLabeledList (u₁ ≫ u₂) r.succ).map _).prod = _
          rw [hfr]; simp
      | cast j' =>
        rw [dihedralBarLinearMap_tprod _ (hval.trans (reflexiveOpToBasedIFas_map_δ_castSucc j'))]
        cases j' using Fin.cases with
        | zero =>
          have hlod : lodaySimplicialHom k A A (SimplexCategory.δ (0 : Fin (n + 1)).castSucc)
              (a₀ ⊗ₜ[k] (⨂ₜ[k] i, a i)) =
              (MulOpposite.op (a 0) • a₀) ⊗ₜ[k] (⨂ₜ[k] i : Fin n, a i.succ) := by
            rw [Fin.castSucc_zero]; exact lodaySimplicial_δ_zero k A A a₀ a
          rw [hlod, tensorConsEquiv_tmul]
          congr 1; ext i; cases i using Fin.cases with
          | zero =>
            rw [fiberLabeledList_ofSimplexHom_σ_eq (0 : Fin (n + 1))]
            simp only [List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte, List.prod_cons,
              List.prod_nil, mul_one, Fin.cases_zero, Fin.castSucc_zero, Fin.cases_succ,
              op_smul_eq_mul]
          | succ r =>
            rw [fiberLabeledList_ofSimplexHom_σ_gt (Fin.succ_pos r)]
            simp
        | succ i₀ =>
          have hlod : lodaySimplicialHom k A A (SimplexCategory.δ i₀.succ.castSucc)
              (a₀ ⊗ₜ[k] (⨂ₜ[k] i, a i)) =
              a₀ ⊗ₜ[k] (⨂ₜ[k] j : Fin n,
                if j = i₀ then a i₀.castSucc * a i₀.succ
                else if j < i₀ then a j.castSucc else a j.succ) :=
            lodaySimplicial_δ_middle k A A i₀ a₀ a
          rw [hlod, tensorConsEquiv_tmul]
          congr 1; ext i; cases i using Fin.cases with
          | zero =>
            rw [fiberLabeledList_ofSimplexHom_σ_lt (Fin.succ_pos i₀)]
            simp
          | succ r =>
            simp only [Fin.cases_succ]
            rcases lt_trichotomy r i₀ with hlt | rfl | hgt
            · rw [fiberLabeledList_ofSimplexHom_σ_lt (Fin.succ_lt_succ_iff.mpr hlt)]
              simp [hlt.ne, hlt]
            · rw [fiberLabeledList_ofSimplexHom_σ_eq r.succ]
              simp
            · rw [fiberLabeledList_ofSimplexHom_σ_gt (Fin.succ_lt_succ_iff.mpr hgt)]
              simp [hgt.ne', not_lt_of_gt hgt])
    (fun n j => by
      apply tensor_pi_hom_ext'' (n := n); intro a₀ a
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap, tensorConsEquiv_tmul]
      have hlod : lodaySimplicialHom k A A (SimplexCategory.σ j) (a₀ ⊗ₜ[k] (⨂ₜ[k] i, a i)) =
          a₀ ⊗ₜ[k] (⨂ₜ[k] i : Fin (n + 1), j.insertNth (α := fun _ => A) (1 : A) a i) :=
        lodaySimplicial_σ k A A j a₀ a
      have hval : (dihedralOpToIFas.map
          (DihedralCategory.ofSimplexHom (SimplexCategory.σ j)).op :
          InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk (n + 1)) =
          (reflexiveOpToBasedIFas.map (ReflexiveCategory.σ j).op).val := by
        have h0 := dihedralOpToIFas_ofSimplexHom (SimplexCategory.σ j)
        rw [← ReflexiveCategory.toReflexive_map_def, ReflexiveCategory.toReflexive_map_σ] at h0
        simpa only [SimplexCategory.len_mk] using h0
      rw [hlod, tensorConsEquiv_tmul,
        dihedralBarLinearMap_tprod _ (hval.trans (reflexiveOpToBasedIFas_map_σ j))]
      congr 1
      refine funext fun i : Fin (n + 2) => ?_
      cases i using Fin.cases with
      | zero =>
        rw [fiberLabeledList_ofSimplexHom_δ_of_eq j.succ 0 0
          (Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j))]
        simp
      | succ r =>
        simp only [Fin.cases_succ]
        rcases lt_trichotomy r j with hlt | rfl | hgt
        · rw [fin_insertNth_const_below j (1 : A) a hlt]
          have hlt' : (r.castPred (Fin.ne_last_of_lt hlt)).succ.castSucc < j.succ :=
            Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ, Fin.coe_castPred]; omega)
          have hsuc : Fin.succAbove j.succ (r.castPred (Fin.ne_last_of_lt hlt)).succ = r.succ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt']; simp
          rw [fiberLabeledList_ofSimplexHom_δ_of_eq j.succ _ _ hsuc]
          simp
        · rw [Fin.insertNth_apply_same, fiberLabeledList_ofSimplexHom_δ_eq r.succ]
          simp
        · rw [fin_insertNth_const_above j (1 : A) a hgt]
          have hle' : j.succ ≤ r.castSucc :=
            Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
          have hsuc : Fin.succAbove j.succ r = r.succ := Fin.succAbove_of_le_castSucc _ _ hle'
          have hne0 : r ≠ 0 := Fin.ne_zero_of_lt hgt
          rw [fiberLabeledList_ofSimplexHom_δ_of_eq j.succ r r.succ hsuc]
          simp only [List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte, List.prod_cons,
            List.prod_nil, mul_one]
          have hr' : r = (r.pred hne0).succ := (Fin.succ_pred r hne0).symm
          conv_lhs => rw [hr', Fin.cases_succ])
    (fun {x y z} f g hf hg => by
      have hl : lodaySimplicialHom k A A (f ≫ g) =
          (lodaySimplicialHom k A A f).comp (lodaySimplicialHom k A A g) := by
        have h' := congrArg ModuleCat.Hom.hom ((lodaySimplicial k A A).map_comp g.op f.op)
        rw [ModuleCat.hom_comp] at h'
        exact h'
      rw [DihedralCategory.ofSimplexHom_comp, dihedralBarLinearMap_comp, hl,
        LinearMap.comp_assoc, hg, ← LinearMap.comp_assoc, hf, LinearMap.comp_assoc])
    φ

private lemma hyperoctahedralBarIFas_comp_τZMod (k A : Type w) [CommRing k] [Ring A]
    [Algebra k A] [StarRing A] [InvolutiveAlgebra k A] (m : ℕ) (s : ZMod (m + 1)) :
    (dihedralBarLinearMap k A (DihedralCategory.τZMod m s).hom).comp
        (tensorConsEquiv k A m).toLinearMap =
      (tensorConsEquiv k A m).toLinearMap.comp (lodayCycleHom k A m s) := by
  apply tensor_pi_hom_ext'' (n := m); intro a₀ a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    tensorConsEquiv_tmul, lodayCycleHom_tmul, tensorConsEquiv_tmul]
  have hτinv : (DihedralCategory.τ m).inv = (DihedralCategory.τZMod m (-1)).hom := by
    apply DihedralCategory.hom_ext
    · rw [DihedralCategory.τ_inv_reflect, DihedralCategory.τZMod_hom_reflect]
    · rw [DihedralCategory.τ_inv_cyclic, DihedralCategory.τZMod_hom_cyclic,
        ← CyclicCategory.τZMod_one]
      change (CyclicCategory.τZMod m 1).symm.hom = _; rw [CyclicCategory.τZMod_symm]
  have hdual_nat (k : ℕ) :
      DihedralCategory.dualHom (DihedralCategory.τZMod m (k : ZMod (m + 1))).hom =
        (DihedralCategory.τZMod m (-(k : ZMod (m + 1)))).hom := by
    induction k with
    | zero =>
      have h0 : (DihedralCategory.τZMod m (0 : ZMod (m + 1))).hom =
          𝟙 (DihedralCategory.mk m) := by
        apply DihedralCategory.hom_ext <;> simp [CyclicCategory.τZMod_zero]
      simp only [Nat.cast_zero, neg_zero, h0, DihedralCategory.dualHom_id]
    | succ k ih =>
      have hstep : (DihedralCategory.τZMod m ((k + 1 : ℕ) : ZMod (m + 1))).hom =
          (DihedralCategory.τZMod m (k : ZMod (m + 1))).hom ≫ (DihedralCategory.τ m).hom := by
        rw [Nat.cast_add, Nat.cast_one, ← DihedralCategory.τZMod_hom_comp,
          DihedralCategory.τZMod_one]
      rw [hstep, DihedralCategory.dualHom_comp, DihedralCategory.dualHom_τ_hom, ih, hτinv,
        DihedralCategory.τZMod_hom_comp]
      congr 2; push_cast; ring
  have hdual : DihedralCategory.dualHom (DihedralCategory.τZMod m s).hom =
      (DihedralCategory.τZMod m (-s)).hom := by
    simpa [ZMod.natCast_zmod_val] using hdual_nat s.val
  have hmap : (dihedralOpToIFas.map (DihedralCategory.τZMod m s).hom.op :
      InvolutiveNonCommSetCat.mk m ⟶ InvolutiveNonCommSetCat.mk m) =
      InvolutiveNonCommSetCat.ofHypHom
        (Hyperoctahedral.inclPerm (m + 1) (cycleSubPerm m (-s))) := by
    change dihedralToIFas.map (DihedralCategory.dualHom (DihedralCategory.τZMod m s).hom) = _
    rw [hdual, dihedralToIFas_of_reflect_false _ (DihedralCategory.τZMod_hom_reflect m (-s)),
      DihedralCategory.τZMod_hom_cyclic]
    have hcyc : (CyclicCategory.τZMod m (-s)).hom =
        (CyclicCategory.τZMod m (-s)).hom ≫ CyclicCategory.ofSimplexHom (𝟙 ⦋m⦌) := by
      rw [CyclicCategory.ofSimplexHom_id, Category.comp_id]
    have hsh : CyclicCategory.cyclicShift (CyclicCategory.τZMod m (-s)).hom = -s := by
      conv_lhs => rw [hcyc]
      have h := CyclicCategory.cyclicShift_τZMod_comp_toCyclic (-s) (𝟙 ⦋m⦌)
      simpa [CyclicCategory.toCyclic_map_def] using h
    have hsp : CyclicCategory.simplexPart (CyclicCategory.τZMod m (-s)).hom = 𝟙 ⦋m⦌ := by
      conv_lhs => rw [hcyc]
      have h := CyclicCategory.simplexPart_τZMod_comp_toCyclic (-s) (𝟙 ⦋m⦌)
      simpa [CyclicCategory.toCyclic_map_def] using h
    rw [hsh, hsp]
    apply InvolutiveNonCommSetCat.hom_ext
    · funext j; simp
    · funext j; simp
    · intro _ _; simp
  rw [dihedralBarLinearMap_tprod _ hmap]
  congr 1; ext i
  have hinv : (cycleSubPerm m (-s)).symm i = cycleSubPerm m s i := by
    rw [Equiv.symm_apply_eq]
    simp [cycleSubPerm_apply, finOfZMod_neg]
  rw [fiberLabeledList_ofHypHom_perm, hinv]
  cases i using Fin.cases <;> simp [cycleSubPerm_apply]

private lemma hyperoctahedralBarIFas_comp_r (k A : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] (m : ℕ) :
    (dihedralBarLinearMap k A (DihedralCategory.r m).hom).comp
        (tensorConsEquiv k A m).toLinearMap =
      (tensorConsEquiv k A m).toLinearMap.comp (lodayReflHom k A A m) := by
  apply tensor_pi_hom_ext'' (n := m); intro a₀ a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    tensorConsEquiv_tmul, lodayReflHom_tmul, tensorConsEquiv_tmul]
  have hval : (dihedralOpToIFas.map (DihedralCategory.r m).hom.op :
      InvolutiveNonCommSetCat.mk m ⟶ InvolutiveNonCommSetCat.mk m) =
      (reflexiveOpToBasedIFas.map (ReflexiveCategory.refl m).hom.op).val := by
    have h1 : (reflexiveOpToBasedIFas.map (ReflexiveCategory.refl m).hom.op).val =
        dihedralToIFas.map (DihedralCategory.dualHom (DihedralCategory.r m).hom) := by
      apply reflexiveOpToBasedIFas_map_val_eq
      · rw [DihedralCategory.r_hom_reflect, ReflexiveCategory.refl_hom_reflect]
      · rw [DihedralCategory.r_hom_cyclic, ReflexiveCategory.refl_hom_simplex,
          CyclicCategory.ofSimplexHom_id]
    exact h1.symm
  rw [dihedralBarLinearMap_tprod _ hval]
  obtain ⟨hfun, hsign, _⟩ := reflexiveOpToBasedIFas_map_refl m
  let u : InvolutiveNonCommSetCat.mk m ⟶ InvolutiveNonCommSetCat.mk m :=
    (reflexiveOpToBasedIFas.map (ReflexiveCategory.refl m).hom.op).val
  congr 1; ext i; cases i using Fin.cases with
  | zero =>
    have hs := fiberLabeledList_eq_singleton u 0 0 (fun j => by
      rw [hfun j]
      constructor
      · intro hj; rw [← DihedralCategory.dunnREval_dunnREval m j, hj]; simp
      · rintro rfl; simp)
    rw [hs, hsign 0]; simp
  | succ r =>
    have hs := fiberLabeledList_eq_singleton u r.succ r.rev.succ (fun j => by
      rw [hfun j]
      constructor
      · intro hj
        rw [← DihedralCategory.dunnREval_dunnREval m j, hj, ← dunnREval_succ_rev r,
          DihedralCategory.dunnREval_dunnREval]
      · rintro rfl; exact dunnREval_succ_rev r)
    rw [hs, hsign r.rev.succ]; simp

private lemma hyperoctahedralBarIFas_comp_dihedralOp_hom (k A : Type w) [CommRing k] [Ring A]
    [Algebra k A] [StarRing A] [InvolutiveAlgebra k A] {m n : ℕ}
    (f : DihedralCategory.mk m ⟶ DihedralCategory.mk n) :
    (dihedralBarLinearMap k A f).comp (tensorConsEquiv k A n).toLinearMap =
      (tensorConsEquiv k A m).toLinearMap.comp (lodayDihedralHom k A f) := by
  let s := CyclicCategory.cyclicShift f.cyclic
  let ψ := CyclicCategory.simplexPart f.cyclic
  have hf : f = (DihedralCategory.rBool m f.reflect).hom ≫
      ((DihedralCategory.τZMod m s).hom ≫ DihedralCategory.ofSimplexHom ψ) := by
    have hcyc : f.cyclic = (CyclicCategory.τZMod m s).hom ≫ CyclicCategory.ofSimplexHom ψ :=
      CyclicCategory.eq_τZMod_comp_toCyclic f.cyclic
    apply DihedralCategory.hom_ext
    · cases f.reflect <;> simp
    · cases f.reflect <;> simp [DihedralCategory.comp_cyclic, DihedralCategory.comp_reflect, hcyc]
  have hψ : (dihedralBarLinearMap k A (DihedralCategory.ofSimplexHom ψ)).comp
      (tensorConsEquiv k A n).toLinearMap =
      (tensorConsEquiv k A m).toLinearMap.comp (lodaySimplicialHom k A A ψ) := by
    simpa only [SimplexCategory.len_mk] using hyperoctahedralBarIFas_comp_ofSimplex k A ψ
  conv_lhs => rw [hf]
  rw [dihedralBarLinearMap_comp, dihedralBarLinearMap_comp]
  simp only [LinearMap.comp_assoc]
  rw [hψ]
  conv_lhs => arg 2; rw [← LinearMap.comp_assoc, hyperoctahedralBarIFas_comp_τZMod]
  dsimp only [lodayDihedralHom]
  cases hε : f.reflect
  · have hrb : (DihedralCategory.rBool m false).hom = 𝟙 (DihedralCategory.mk m) := by
      apply DihedralCategory.hom_ext <;> simp
    rw [hrb, dihedralBarLinearMap_id, LinearMap.id_comp]
    simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.id_comp, LinearMap.comp_assoc]
    rfl
  · have hr : (DihedralCategory.rBool m true).hom = (DihedralCategory.r m).hom := rfl
    rw [hr]
    conv_lhs => arg 2; rw [LinearMap.comp_assoc]
    rw [← LinearMap.comp_assoc, hyperoctahedralBarIFas_comp_r, LinearMap.comp_assoc]
    simp only [↓reduceIte]
    rfl

private lemma lodayDihedralHom_id (k A : Type w) [CommRing k] [Ring A] [Algebra k A] [StarRing A]
    [InvolutiveAlgebra k A] (m : ℕ) :
    lodayDihedralHom k A (𝟙 (DihedralCategory.mk m)) = LinearMap.id := by
  have h := hyperoctahedralBarIFas_comp_dihedralOp_hom k A (𝟙 (DihedralCategory.mk m))
  rw [dihedralBarLinearMap_id, LinearMap.id_comp] at h
  apply LinearMap.ext; intro v
  exact (tensorConsEquiv k A m).injective (LinearMap.congr_fun h.symm v)

private lemma lodayDihedralHom_comp (k A : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] {x y z : ℕ}
    (g : DihedralCategory.mk z ⟶ DihedralCategory.mk y)
    (f : DihedralCategory.mk y ⟶ DihedralCategory.mk x) :
    lodayDihedralHom k A (g ≫ f) = (lodayDihedralHom k A g).comp (lodayDihedralHom k A f) := by
  have hgf := hyperoctahedralBarIFas_comp_dihedralOp_hom k A (g ≫ f)
  have hf := hyperoctahedralBarIFas_comp_dihedralOp_hom k A f
  have hg := hyperoctahedralBarIFas_comp_dihedralOp_hom k A g
  rw [dihedralBarLinearMap_comp, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hg,
    LinearMap.comp_assoc] at hgf
  apply LinearMap.ext; intro v
  exact (tensorConsEquiv k A z).injective (LinearMap.congr_fun hgf.symm v)

/-- **Dihedral Loday functor** `L(A) : ΔDᵒᵖ ⥤ Mod_k`. -/
@[expose] noncomputable def lodayDihedral (k A : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] :
    DihedralCategoryᵒᵖ ⥤ ModuleCat.{w} k where
  obj X := ModuleCat.of k (A ⊗[k] (⨂[k] (_ : Fin X.unop.len), A))
  map f := ModuleCat.ofHom (lodayDihedralHom k A f.unop)
  map_id X := by exact ModuleCat.hom_ext (lodayDihedralHom_id k A X.unop.len)
  map_comp {X Y Z} f g := by
    exact ModuleCat.hom_ext (lodayDihedralHom_comp k A g.unop f.unop)

/-- Restricting `lodayDihedral k A` along `ΔRᵒᵖ ⥤ ΔDᵒᵖ` recovers `lodayReflexive k A A`. -/
theorem lodayDihedral_toReflexive (k A : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] :
    DihedralCategory.reflexiveToDihedral.op ⋙ lodayDihedral k A = lodayReflexive k A A :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun {X Y} f => by
    cases X with | op X => cases Y with | op Y =>
    cases X with | mk n => cases Y with | mk m =>
    apply ModuleCat.hom_ext
    change ModuleCat.Hom.hom (𝟙 _ ≫ (lodayDihedral k A).map
        (DihedralCategory.reflexiveToDihedral.op.map f) ≫ 𝟙 _) =
      ((lodayReflexive k A A).map f).hom
    simp only [Category.id_comp, Category.comp_id]
    let d : DihedralCategory.mk m ⟶ DihedralCategory.mk n :=
      ⟨f.unop.reflect, CyclicCategory.ofSimplexHom f.unop.simplex⟩
    change lodayDihedralHom k A d =
      (if f.unop.reflect then lodayReflHom k A A _ else LinearMap.id).comp
        (lodaySimplicialHom k A A f.unop.simplex)
    dsimp only [lodayDihedralHom]
    have hcs : CyclicCategory.cyclicShift d.cyclic = (0 : ZMod (m + 1)) := by
      have h := CyclicCategory.cyclicShift_τZMod_comp_toCyclic (0 : ZMod (m + 1)) f.unop.simplex
      simpa [d, CyclicCategory.toCyclic_map_def] using h
    have hsp : CyclicCategory.simplexPart d.cyclic = f.unop.simplex := by
      have h := CyclicCategory.simplexPart_τZMod_comp_toCyclic (0 : ZMod (m + 1)) f.unop.simplex
      simpa [d, CyclicCategory.toCyclic_map_def] using h
    have hcyc0 : lodayCycleHom k A m 0 = LinearMap.id := by
      apply tensor_pi_hom_ext'' (n := m); intro a₀ a
      simp [lodayCycleHom_tmul]
    rw [hcs, hsp, hcyc0, LinearMap.id_comp]

/-- Action of the cyclic generator `t_{n+1}` on `L(A)`. -/
theorem lodayDihedral_τ (k A : Type w) [CommRing k] [Ring A] [Algebra k A] [StarRing A]
    [InvolutiveAlgebra k A] (n : ℕ) (a₀ : A) (a : Fin n → A) :
    (lodayDihedral k A).map (DihedralCategory.τ n).hom.op (a₀ ⊗ₜ[k] (⨂ₜ[k] i, a i)) =
      Fin.cases a₀ a (cycleSubPerm n 1 0) ⊗ₜ[k]
        (⨂ₜ[k] i : Fin n, Fin.cases a₀ a (cycleSubPerm n 1 i.succ)) := by
  change lodayDihedralHom k A (DihedralCategory.τ n).hom (a₀ ⊗ₜ[k] (⨂ₜ[k] i, a i)) = _
  dsimp only [lodayDihedralHom]
  have hr : (DihedralCategory.τ n).hom.reflect = false := rfl
  have hcs : CyclicCategory.cyclicShift (DihedralCategory.τ n).hom.cyclic = 1 :=
    CyclicCategory.cyclicShift_τ_hom n
  have hsp : CyclicCategory.simplexPart (DihedralCategory.τ n).hom.cyclic = 𝟙 ⦋n⦌ := by
    have h1 : (DihedralCategory.τ n).hom.cyclic =
        (CyclicCategory.τZMod n 1).hom ≫ CyclicCategory.ofSimplexHom (𝟙 ⦋n⦌) := by
      rw [CyclicCategory.ofSimplexHom_id, Category.comp_id, CyclicCategory.τZMod_one]; rfl
    rw [h1]
    change CyclicCategory.simplexPart ((CyclicCategory.τZMod n 1).hom ≫
      CyclicCategory.toCyclic.map (𝟙 ⦋n⦌)) = 𝟙 ⦋n⦌
    exact CyclicCategory.simplexPart_τZMod_comp_toCyclic 1 (𝟙 ⦋n⦌)
  have hid : lodaySimplicialHom k A A (𝟙 ⦋n⦌) = LinearMap.id :=
    congrArg ModuleCat.Hom.hom ((lodaySimplicial k A A).map_id (op ⦋n⦌))
  rw [hr]
  simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.id_comp, hcs, hsp, hid, LinearMap.comp_id,
    lodayCycleHom_tmul]

/-- Explicit cyclic shift `t_{n+2}(a₀ ⊗ a₁ ⊗ ⋯ ⊗ a_{n+1}) = a_{n+1} ⊗ a₀ ⊗ ⋯ ⊗ a_n`
on `L(A)`. -/
theorem lodayDihedral_τ_succ (k A : Type w) [CommRing k] [Ring A] [Algebra k A] [StarRing A]
    [InvolutiveAlgebra k A] (n : ℕ) (a₀ : A) (a : Fin (n + 1) → A) :
    (lodayDihedral k A).map (DihedralCategory.τ (n + 1)).hom.op (a₀ ⊗ₜ[k] (⨂ₜ[k] i, a i)) =
      a (Fin.last n) ⊗ₜ[k]
        (⨂ₜ[k] i : Fin (n + 1), Fin.cases a₀ (fun r : Fin n => a r.castSucc) i) := by
  rw [lodayDihedral_τ]
  have h1 : finOfZMod (n + 1) (1 : ZMod (n + 2)) = 1 := by
    apply Fin.ext; rw [finOfZMod_val]; exact @ZMod.val_one (n + 2) ⟨by omega⟩
  have h0 : cycleSubPerm (n + 1) 1 0 = (Fin.last n).succ := by
    rw [cycleSubPerm_apply, h1]
    apply Fin.ext; simp
  rw [h0, Fin.cases_succ]
  congr 2; ext i
  cases i using Fin.cases with
  | zero =>
    have h0' : cycleSubPerm (n + 1) 1 (0 : Fin (n + 1)).succ = 0 := by
      rw [cycleSubPerm_apply, h1]; simp
    rw [h0', Fin.cases_zero, Fin.cases_zero]
  | succ r =>
    have hs' : cycleSubPerm (n + 1) 1 r.succ.succ = r.castSucc.succ := by
      rw [cycleSubPerm_apply, h1]
      apply Fin.ext
      have hr : r.val < n := r.isLt
      have h1' : (1 : Fin (n + 2)).val = 1 := by simp
      rw [Fin.val_sub, h1']
      simp only [Fin.val_succ, Fin.val_castSucc]
      rw [show n + 1 + 1 - 1 + (r.val + 1 + 1) = (n + 1 + 1) + (r.val + 1) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hs', Fin.cases_succ, Fin.cases_succ]

/-- Action of the reflection generator `r_{n+1}` on `L(A)`. -/
theorem lodayDihedral_r (k A : Type w) [CommRing k] [Ring A] [Algebra k A] [StarRing A]
    [InvolutiveAlgebra k A] (n : ℕ) (a₀ : A) (a : Fin n → A) :
    (lodayDihedral k A).map (DihedralCategory.r n).hom.op (a₀ ⊗ₜ[k] (⨂ₜ[k] i, a i)) =
      star a₀ ⊗ₜ[k] (⨂ₜ[k] i : Fin n, star (a i.rev)) := by
  change lodayDihedralHom k A (DihedralCategory.r n).hom (a₀ ⊗ₜ[k] (⨂ₜ[k] i, a i)) = _
  dsimp only [lodayDihedralHom]
  have hr : (DihedralCategory.r n).hom.reflect = true := rfl
  have hcs : CyclicCategory.cyclicShift (DihedralCategory.r n).hom.cyclic = 0 := by
    rw [DihedralCategory.r_hom_cyclic, ← CyclicCategory.ofSimplexHom_id ⦋n⦌]
    have h := CyclicCategory.cyclicShift_τZMod_comp_toCyclic (0 : ZMod (n + 1)) (𝟙 ⦋n⦌)
    simpa [CyclicCategory.toCyclic_map_def] using h
  have hsp : CyclicCategory.simplexPart (DihedralCategory.r n).hom.cyclic = 𝟙 ⦋n⦌ := by
    rw [DihedralCategory.r_hom_cyclic, ← CyclicCategory.ofSimplexHom_id ⦋n⦌]
    have h := CyclicCategory.simplexPart_τZMod_comp_toCyclic (0 : ZMod (n + 1)) (𝟙 ⦋n⦌)
    simpa [CyclicCategory.toCyclic_map_def] using h
  have hcyc0 : lodayCycleHom k A n 0 = LinearMap.id := by
    apply tensor_pi_hom_ext'' (n := n); intro a₀' a'
    simp [lodayCycleHom_tmul]
  have hid : lodaySimplicialHom k A A (𝟙 ⦋n⦌) = LinearMap.id :=
    congrArg ModuleCat.Hom.hom ((lodaySimplicial k A A).map_id (op ⦋n⦌))
  rw [hr, hcs, hsp, hcyc0, hid, LinearMap.comp_id]
  simp [lodayReflHom_tmul]

/-- **Dihedral homology of an involutive algebra `A`**: `HD_n(A) = Tor_n^{ΔDᵒᵖ}(k*, L(A))`. -/
@[expose] noncomputable def dihedralHomologyAlg (k A : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] (n : ℕ) : ModuleCat.{w} k :=
  dihedralHomology.{w} k n (lodayDihedral.{w} k A)

/-- For any involutive `k`-algebra `A`, `H_A ∘ i ∘ D ≅ L(A)` as functors `ΔDᵒᵖ ⥤ Mod_k`. -/
noncomputable def dihedralOp_comp_hyperoctahedralBarIFas_iso (k A : Type w) [CommRing k] [Ring A]
    [Algebra k A] [StarRing A] [InvolutiveAlgebra k A] :
    dihedralOpToIFas ⋙ hyperoctahedralBarIFas k A ≅ lodayDihedral k A :=
  NatIso.ofComponents
    (fun X => (LinearEquiv.toModuleIso (tensorConsEquiv k A X.unop.len)).symm)
    fun {X Y} f => by
      cases X with | op X => cases Y with | op Y =>
      cases X with | mk n => cases Y with | mk m =>
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp]
      change (tensorConsEquiv k A m).symm.toLinearMap.comp (dihedralBarLinearMap k A f.unop) =
        (lodayDihedralHom k A f.unop).comp (tensorConsEquiv k A n).symm.toLinearMap
      have h := hyperoctahedralBarIFas_comp_dihedralOp_hom k A f.unop
      apply LinearMap.ext; intro v
      have hv := LinearMap.congr_fun h ((tensorConsEquiv k A n).symm v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply] at hv
      exact (tensorConsEquiv k A m).symm_apply_eq.mpr hv

end DihedralLoday

end Papers.arxiv_2401_12884
