module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadmir Kudin, Enes Pasalic, Alexandr
   Polujan, Fengrong Zhang, "When does a bent concatenation not belong to the completed
   Maiorana-McFarland class?", arXiv:2404.16220 (v1), https://arxiv.org/abs/2404.16220. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16220.DesignGH

/-!
# Affine Transformations and Bent Extensions Outside $\mathcal{M}^\#$

This module formalizes the bent extension and cardinality results from the design section of
Kudin–Pasalic–Polujan–Zhang (`arXiv:2404.16220v1`), together with the
affine-transformation theorem for $g \Vert (q \circ A) \Vert g \Vert (q \circ A + 1)$ under
standard Lean axioms.

## Main declarations

- `cor_withoutaffinederivatives1`: for any bent function $g$ on $\mathbb{F}_2^n$ ($n \ge 6$),
  there exists a bent function $f$ on $\mathbb{F}_2^{n+2}$ outside $\mathcal{M}^\#$ with
  $f(x, 0, 0) = g(x)$ for all $x \in \mathbb{F}_2^n$.
- `card_bent_outside_MM_gt`: for even $n \ge 6$, the number of $(n+2)$-variable bent functions
  outside $\mathcal{M}^\#$ strictly exceeds the number of $n$-variable bent functions.
- `theo_affinetransform`: for any $g \in \mathcal{M}^\#$ and bent $q$ on $\mathbb{F}_2^n$
  ($n \ge 6$) with a unique $(n / 2)$-dimensional $\mathcal{M}$-subspace, there exist linear
  automorphisms $A, B$ placing $g \Vert (q \circ A) \Vert g \Vert (q \circ A + 1)$ inside
  $\mathcal{M}^\#$ and $g \Vert (q \circ B) \Vert g \Vert (q \circ B + 1)$ outside
  $\mathcal{M}^\#$.
- `theo_affinetransform_witness`: joint non-vacuity instantiation of `theo_affinetransform` for
  all $n = 2m$ with $m \ge 3$.

## Source correspondence

Design section (`\label{sec:design}`: `\label{cor: withoutaffinederivatives1}`, cardinality
remark, and `\label{theo: affinetransform}`) of Kudin–Pasalic–Polujan–Zhang
(`arXiv:2404.16220v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_16220

section AffineTransformDesign

private lemma exists_isBent_unique_isMSubspace_cast
    {m n : ℕ} (hm : 3 ≤ m) (hmn : 2 * m = n) :
    ∃ q : (Fin n → ZMod 2) → ZMod 2,
      IsBent q ∧
        ∃! V : Submodule (ZMod 2) (Fin n → ZMod 2),
          IsMSubspace q V ∧ Module.finrank (ZMod 2) V = m := by
  subst hmn
  obtain ⟨q, hq_bent, _, hq_uniq⟩ := exists_isBent_unique_isMSubspace hm
  exact ⟨q, hq_bent, hq_uniq⟩

private lemma exists_isBent_unique_isMSubspace_of_even
    {n : ℕ} (hn_even : Even n) (hn6 : 6 ≤ n) :
    ∃ q : (Fin n → ZMod 2) → ZMod 2,
      IsBent q ∧
        ∃! V : Submodule (ZMod 2) (Fin n → ZMod 2),
          IsMSubspace q V ∧ Module.finrank (ZMod 2) V = n / 2 := by
  have hm : 3 ≤ n / 2 := by omega
  have hmn : 2 * (n / 2) = n := by
    rcases hn_even with ⟨k, rfl⟩
    omega
  exact exists_isBent_unique_isMSubspace_cast hm hmn

private lemma isBent_comp_linearEquiv {n : ℕ} {q : (Fin n → ZMod 2) → ZMod 2}
    (hq : IsBent q) (A : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    IsBent (fun x ↦ q (A x)) :=
  isBent_of_isEAEquiv hq
    ⟨A.toAffineEquiv, AffineMap.const (ZMod 2) _ 0, fun x ↦ by simp⟩

private lemma exists_linearEquiv_concat4_not_inCompletedMM {n : ℕ} (hn6 : 6 ≤ n)
    {g q : (Fin n → ZMod 2) → ZMod 2} (hg : IsBent g) (hq_bent : IsBent q)
    (hq_uniq : ∃! V : Submodule (ZMod 2) (Fin n → ZMod 2),
      IsMSubspace q V ∧ Module.finrank (ZMod 2) V = n / 2) :
    ∃ B : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2),
      IsBent (concat4 g (fun x ↦ q (B x)) g (fun x ↦ q (B x) + 1)) ∧
      ¬ InCompletedMM (concat4 g (fun x ↦ q (B x)) g (fun x ↦ q (B x) + 1)) := by
  rcases hq_uniq with ⟨V, ⟨hV_sub, hV_dim⟩, hV_uniq⟩
  have hn2 : 2 ≤ n := by omega
  obtain ⟨a, b, hab⟩ := exists_secondDeriv_ne_zero_of_isBent hn2 hg
  have hV2 : 2 ≤ Module.finrank (ZMod 2) V := by omega
  obtain ⟨B, hBa, hBb⟩ := exists_linearEquiv_pair_mem V hV2 a b
  let h' : (Fin n → ZMod 2) → ZMod 2 := fun x ↦ q (B x)
  have hh'_bent : IsBent h' := isBent_comp_linearEquiv hq_bent B
  refine ⟨B, isBent_concat4_ghg_succ hg hh'_bent, fun hMM ↦ ?_⟩
  obtain ⟨U, hUg, hUh', hUdim⟩ := (inCompletedMM_concat4_ghg_succ_iff hg hh'_bent).mp hMM
  have hUV : U.map B.toLinearMap = V := by
    apply hV_uniq (U.map B.toLinearMap)
    refine ⟨(isMSubspace_comp_linearEquiv q B U).mp hUh', ?_⟩
    rw [LinearEquiv.finrank_map_eq B U, hUdim]
  have haU : a ∈ U := by
    have hmem : B a ∈ U.map B.toLinearMap := hUV.symm ▸ hBa
    rcases Submodule.mem_map.mp hmem with ⟨a', ha', haa'⟩
    exact B.injective haa' ▸ ha'
  have hbU : b ∈ U := by
    have hmem : B b ∈ U.map B.toLinearMap := hUV.symm ▸ hBb
    rcases Submodule.mem_map.mp hmem with ⟨b', hb', hbb'⟩
    exact B.injective hbb' ▸ hb'
  exact hab (hUg a haU b hbU)

/-- For any bent function $g : \mathbb{F}_2^n \to \mathbb{F}_2$ with $n \ge 6$, there exists a
bent function $f : \mathbb{F}_2^{n+2} \to \mathbb{F}_2$ outside $\mathcal{M}^\#$ satisfying
$f(x, 0, 0) = g(x)$ for all $x \in \mathbb{F}_2^n$. -/
theorem cor_withoutaffinederivatives1 {n : ℕ} (hn6 : 6 ≤ n)
    {g : (Fin n → ZMod 2) → ZMod 2} (hg : IsBent g) :
    ∃ f : (Fin (n + 2) → ZMod 2) → ZMod 2,
      IsBent f ∧ ¬ InCompletedMM f ∧
        ∀ x : Fin n → ZMod 2, f (Fin.snoc (Fin.snoc x 0) 0) = g x := by
  obtain ⟨q, hq_bent, hq_uniq⟩ := exists_isBent_unique_isMSubspace_of_even hg.1 hn6
  obtain ⟨B, hf_bent, hf_notMM⟩ :=
    exists_linearEquiv_concat4_not_inCompletedMM hn6 hg hq_bent hq_uniq
  exact ⟨concat4 g (fun x ↦ q (B x)) g (fun x ↦ q (B x) + 1),
    hf_bent, hf_notMM, fun x ↦ concat4_snoc_zero_zero _ _ _ _ x⟩

/-- For every even $n \ge 6$, the number of bent functions on $\mathbb{F}_2^{n+2}$ outside
$\mathcal{M}^\#$ strictly exceeds the total number of bent functions on $\mathbb{F}_2^n$. -/
theorem card_bent_outside_MM_gt {n : ℕ} (hn_even : Even n) (hn6 : 6 ≤ n) :
    Nat.card {g : (Fin n → ZMod 2) → ZMod 2 // IsBent g} <
      Nat.card {f : (Fin (n + 2) → ZMod 2) → ZMod 2 // IsBent f ∧ ¬ InCompletedMM f} := by
  classical
  let φ : {g : (Fin n → ZMod 2) → ZMod 2 // IsBent g} →
      {f : (Fin (n + 2) → ZMod 2) → ZMod 2 // IsBent f ∧ ¬ InCompletedMM f} :=
    fun g ↦
      ⟨Classical.choose (cor_withoutaffinederivatives1 hn6 g.2),
        (Classical.choose_spec (cor_withoutaffinederivatives1 hn6 g.2)).1,
        (Classical.choose_spec (cor_withoutaffinederivatives1 hn6 g.2)).2.1⟩
  have hφ_slice : ∀ (g : {g : (Fin n → ZMod 2) → ZMod 2 // IsBent g}) (x : Fin n → ZMod 2),
      (φ g).1 (Fin.snoc (Fin.snoc x 0) 0) = g.1 x :=
    fun g x ↦ (Classical.choose_spec (cor_withoutaffinederivatives1 hn6 g.2)).2.2 x
  have hφ_inj : Function.Injective φ := by
    intro g₁ g₂ h12
    apply Subtype.ext
    ext x
    have hx := congrFun (congrArg Subtype.val h12) (Fin.snoc (Fin.snoc x 0) 0)
    simpa [hφ_slice] using hx
  obtain ⟨g₀, hg₀_bent, hg₀_uniq⟩ := exists_isBent_unique_isMSubspace_of_even hn_even hn6
  obtain ⟨B, hf₁_bent, hf₁_notMM⟩ :=
    exists_linearEquiv_concat4_not_inCompletedMM hn6 hg₀_bent hg₀_bent hg₀_uniq
  let h' : (Fin n → ZMod 2) → ZMod 2 := fun x ↦ g₀ (B x)
  let h'' : (Fin n → ZMod 2) → ZMod 2 := fun x ↦ h' x + 1
  have hh'_bent : IsBent h' := isBent_comp_linearEquiv hg₀_bent B
  have hh''_bent : IsBent h'' := isBent_add_one hh'_bent
  let f₁ : {f : (Fin (n + 2) → ZMod 2) → ZMod 2 // IsBent f ∧ ¬ InCompletedMM f} :=
    ⟨concat4 g₀ h' g₀ (fun x ↦ h' x + 1), hf₁_bent, hf₁_notMM⟩
  have hf₂_notMM : ¬ InCompletedMM (concat4 g₀ h'' g₀ (fun x ↦ h'' x + 1)) := by
    intro hMM
    obtain ⟨V, hVg₀, hVh'', hVdim⟩ :=
      (inCompletedMM_concat4_ghg_succ_iff hg₀_bent hh''_bent).mp hMM
    have hVh' : IsMSubspace h' V := (isMSubspace_add_const h' 1 V).mp hVh''
    exact hf₁_notMM ((inCompletedMM_concat4_ghg_succ_iff hg₀_bent hh'_bent).mpr
      ⟨V, hVg₀, hVh', hVdim⟩)
  let f₂ : {f : (Fin (n + 2) → ZMod 2) → ZMod 2 // IsBent f ∧ ¬ InCompletedMM f} :=
    ⟨concat4 g₀ h'' g₀ (fun x ↦ h'' x + 1),
      isBent_concat4_ghg_succ hg₀_bent hh''_bent, hf₂_notMM⟩
  have hf₁₂ : f₁ ≠ f₂ := by
    intro heq
    have hval := congrFun (congrArg Subtype.val heq) (Fin.snoc (Fin.snoc 0 1) 0)
    simp only [f₁, f₂, concat4_snoc_one_zero, h''] at hval
    have h01 : (0 : ZMod 2) = 1 := by
      have hsum := congrArg (· + h' 0) hval
      rw [zmod2_add_self, add_comm (h' 0) 1, add_assoc, zmod2_add_self, add_zero] at hsum
      exact hsum
    exact zero_ne_one h01
  have hfExtra :
      ∃ fExtra : {f : (Fin (n + 2) → ZMod 2) → ZMod 2 // IsBent f ∧ ¬ InCompletedMM f},
        fExtra ∉ Set.range φ := by
    by_cases h1 : f₁ = φ ⟨g₀, hg₀_bent⟩
    · refine ⟨f₂, ?_⟩
      rintro ⟨g, hg⟩
      have hgg₀ : g = ⟨g₀, hg₀_bent⟩ := by
        apply Subtype.ext
        ext x
        have hx := congrFun (congrArg Subtype.val hg) (Fin.snoc (Fin.snoc x 0) 0)
        simpa [hφ_slice, f₂, concat4_snoc_zero_zero] using hx
      subst hgg₀
      exact hf₁₂ (h1.trans hg)
    · refine ⟨f₁, ?_⟩
      rintro ⟨g, hg⟩
      have hgg₀ : g = ⟨g₀, hg₀_bent⟩ := by
        apply Subtype.ext
        ext x
        have hx := congrFun (congrArg Subtype.val hg) (Fin.snoc (Fin.snoc x 0) 0)
        simpa [hφ_slice, f₁, concat4_snoc_zero_zero] using hx
      subst hgg₀
      exact h1 hg.symm
  obtain ⟨fExtra, hfExtra_notMem⟩ := hfExtra
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem φ hφ_inj hfExtra_notMem

/-- Let $g \in \mathcal{M}^\#$ and let $q$ be a bent function on $\mathbb{F}_2^n$ ($n \ge 6$)
admitting a unique $(n / 2)$-dimensional $\mathcal{M}$-subspace. Then there exist linear
automorphisms $A$ and $B$ of $\mathbb{F}_2^n$ such that $g \Vert (q \circ A) \Vert g \Vert
(q \circ A + 1)$ is bent and lies in $\mathcal{M}^\#$, while $g \Vert (q \circ B) \Vert g \Vert
(q \circ B + 1)$ is bent and lies outside $\mathcal{M}^\#$. -/
theorem theo_affinetransform {n : ℕ} (hn6 : 6 ≤ n)
    {g q : (Fin n → ZMod 2) → ZMod 2}
    (hg_mm : InCompletedMM g) (hq_bent : IsBent q)
    (hq_uniq : ∃! V : Submodule (ZMod 2) (Fin n → ZMod 2),
      IsMSubspace q V ∧ Module.finrank (ZMod 2) V = n / 2) :
    ∃ (A B : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)),
      IsBent (concat4 g (fun x ↦ q (A x)) g (fun x ↦ q (A x) + 1)) ∧
      InCompletedMM (concat4 g (fun x ↦ q (A x)) g (fun x ↦ q (A x) + 1)) ∧
      IsBent (concat4 g (fun x ↦ q (B x)) g (fun x ↦ q (B x) + 1)) ∧
      ¬ InCompletedMM (concat4 g (fun x ↦ q (B x)) g (fun x ↦ q (B x) + 1)) := by
  have hg_bent : IsBent g := hg_mm.isBent
  obtain ⟨V, ⟨hV_sub, hV_dim⟩, hV_uniq⟩ := hq_uniq
  obtain ⟨W, hW_sub, hW_dim⟩ := (inCompletedMM_iff_exists_isMSubspace hg_bent).mp hg_mm
  obtain ⟨A, hAW⟩ := exists_linearEquiv_map_eq W V (hW_dim.trans hV_dim.symm)
  let h : (Fin n → ZMod 2) → ZMod 2 := fun x ↦ q (A x)
  have hh_bent : IsBent h := isBent_comp_linearEquiv hq_bent A
  have hW_h : IsMSubspace h W := (isMSubspace_comp_linearEquiv q A W).mpr (hAW ▸ hV_sub)
  have hA_bent : IsBent (concat4 g h g (fun x ↦ h x + 1)) :=
    isBent_concat4_ghg_succ hg_bent hh_bent
  have hA_mm : InCompletedMM (concat4 g h g (fun x ↦ h x + 1)) :=
    (inCompletedMM_concat4_ghg_succ_iff hg_bent hh_bent).mpr ⟨W, hW_sub, hW_h, hW_dim⟩
  obtain ⟨B, hB_bent, hB_notMM⟩ :=
    exists_linearEquiv_concat4_not_inCompletedMM hn6 hg_bent hq_bent
      ⟨V, ⟨hV_sub, hV_dim⟩, hV_uniq⟩
  exact ⟨A, B, hA_bent, hA_mm, hB_bent, hB_notMM⟩

/-- Joint non-vacuity witness for `theo_affinetransform`: for every $m \ge 3$ (in particular
$m = 3$, $n = 6$), taking $g = q$ from `exists_isBent_unique_isMSubspace` satisfies all
hypotheses of `theo_affinetransform`, yielding explicit linear automorphisms $A, B$ whose
concatenations lie inside and outside $\mathcal{M}^\#$ respectively. -/
theorem theo_affinetransform_witness {m : ℕ} (hm : 3 ≤ m) :
    ∃ (g q : (Fin (2 * m) → ZMod 2) → ZMod 2)
      (A B : (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)),
      InCompletedMM g ∧ IsBent q ∧
      (∃! V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        IsMSubspace q V ∧ Module.finrank (ZMod 2) V = (2 * m) / 2) ∧
      IsBent (concat4 g (fun x ↦ q (A x)) g (fun x ↦ q (A x) + 1)) ∧
      InCompletedMM (concat4 g (fun x ↦ q (A x)) g (fun x ↦ q (A x) + 1)) ∧
      IsBent (concat4 g (fun x ↦ q (B x)) g (fun x ↦ q (B x) + 1)) ∧
      ¬ InCompletedMM (concat4 g (fun x ↦ q (B x)) g (fun x ↦ q (B x) + 1)) := by
  obtain ⟨q, hq_bent, hq_mm, hq_uniq⟩ := exists_isBent_unique_isMSubspace hm
  have hdiv : (2 * m) / 2 = m := by omega
  have hq_uniq' : ∃! V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
      IsMSubspace q V ∧ Module.finrank (ZMod 2) V = (2 * m) / 2 := by
    simpa [hdiv] using hq_uniq
  have hq_in : InCompletedMM q := ⟨m, rfl, q, hq_mm, isEAEquiv_refl q⟩
  have hn6 : 6 ≤ 2 * m := by omega
  obtain ⟨A, B, hA_bent, hA_in, hB_bent, hB_out⟩ :=
    theo_affinetransform hn6 hq_in hq_bent hq_uniq'
  exact ⟨q, q, A, B, hq_in, hq_bent, hq_uniq', hA_bent, hA_in, hB_bent, hB_out⟩

end AffineTransformDesign

end Papers.arxiv_2404_16220
