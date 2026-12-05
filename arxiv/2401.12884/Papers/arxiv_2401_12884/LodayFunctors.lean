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

public import Papers.arxiv_2401_12884.InvolutiveAlgebrasAndBars

/-!
# Simplicial and Reflexive Loday Functors

This module formalizes Definitions 4.3 and 4.4 of Graves (`arXiv:2401.12884`):
* `lodaySimplicial k A M : SimplexCategoryᵒᵖ ⥤ ModuleCat.{w} k` (`L(A, M)`) with explicit face
  and degeneracy formulas (`lodaySimplicial_δ_zero`, `lodaySimplicial_δ_middle`,
  `lodaySimplicial_δ_last`, `lodaySimplicial_σ`).
* `lodayReflexive k A M : ReflexiveCategoryᵒᵖ ⥤ ModuleCat.{w} k` (`L(A, M)` on `ΔRᵒᵖ`) and
  `reflexiveHomologyAlg k A M n` (`HR_n(A, M)`).
-/

public section

namespace Papers.arxiv_2401_12884

open CategoryTheory Opposite Simplicial
open scoped TensorProduct

/-! ### 1. Monotone Interval Slices and Products -/

section SliceProducts

/-- Ordered list of indices `i : Fin n` with `l ≤ i.val < u`. -/
@[expose] def lodaySlice {n : ℕ} (l u : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun i => l ≤ i.val ∧ i.val < u

/-- Ordered product `∏_{l ≤ i < u} a i` in `A`. -/
@[expose] def lodaySliceProd {A : Type*} [Ring A] {n : ℕ} (a : Fin n → A) (l u : ℕ) : A :=
  ((lodaySlice (n := n) l u).map a).prod

private lemma mem_lodaySlice_iff {n : ℕ} (l u : ℕ) (i : Fin n) :
    i ∈ lodaySlice (n := n) l u ↔ l ≤ i.val ∧ i.val < u := by
  simp [lodaySlice]

private lemma nodup_lodaySlice {n : ℕ} (l u : ℕ) : (lodaySlice (n := n) l u).Nodup :=
  (List.nodup_finRange n).filter _

private lemma lodaySlice_empty {n : ℕ} {l u : ℕ} (h : u ≤ l) :
    lodaySlice (n := n) l u = [] := by
  rw [lodaySlice, List.filter_eq_nil_iff]
  intro i _; simp; omega

private lemma lodaySliceProd_empty {A : Type*} [Ring A] {n : ℕ} (a : Fin n → A)
    {l u : ℕ} (h : u ≤ l) : lodaySliceProd a l u = 1 := by
  simp [lodaySliceProd, lodaySlice_empty h]

private lemma lodaySlice_singleton {n : ℕ} (i : Fin n) :
    lodaySlice (n := n) i.val (i.val + 1) = [i] := by
  have hnd := nodup_lodaySlice (n := n) i.val (i.val + 1)
  cases hl : lodaySlice (n := n) i.val (i.val + 1) with
  | nil =>
    have hm : i ∈ lodaySlice (n := n) i.val (i.val + 1) :=
      (mem_lodaySlice_iff _ _ _).mpr ⟨le_rfl, Nat.lt_succ_self _⟩
    rw [hl] at hm; simp at hm
  | cons a rest =>
    have ha : a = i := by
      have hm := (mem_lodaySlice_iff (n := n) i.val (i.val + 1) a).mp (by rw [hl]; simp)
      exact Fin.ext (by omega)
    subst ha
    cases rest with
    | nil => rfl
    | cons b rest' =>
      have hb : b = a := by
        have hm := (mem_lodaySlice_iff (n := n) a.val (a.val + 1) b).mp (by rw [hl]; simp)
        exact Fin.ext (by omega)
      subst hb; rw [hl] at hnd; simp at hnd

private lemma lodaySliceProd_singleton {A : Type*} [Ring A] {n : ℕ} (a : Fin n → A)
    (i : Fin n) : lodaySliceProd a i.val (i.val + 1) = a i := by
  simp [lodaySliceProd, lodaySlice_singleton]

private lemma pairwise_lt_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by simpa [Fin.lt_def] using h

private lemma filter_split_of_pairwise {n : ℕ} (xs : List (Fin n)) (hpw : xs.Pairwise (· < ·))
    (m : ℕ) (p q r : Fin n → Bool)
    (hq : ∀ i, q i = true → i.val < m)
    (hr : ∀ i, r i = true → m ≤ i.val)
    (hpqr : ∀ i, p i = true ↔ q i = true ∨ r i = true) :
    xs.filter p = xs.filter q ++ xs.filter r := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hpw_rest : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hlt_rest : ∀ y ∈ rest, x < y := (List.pairwise_cons.mp hpw).1
    have ih' := ih hpw_rest
    by_cases hxm : x.val < m
    · have hrx : r x = false := by
        cases h : r x
        · rfl
        · have := hr x h; omega
      by_cases hqx : q x = true
      · have hpx : p x = true := (hpqr x).mpr (Or.inl hqx)
        simp [hpx, hqx, hrx, ih']
      · have hqxf : q x = false := Bool.eq_false_iff.mpr hqx
        have hpxf : p x = false := Bool.eq_false_iff.mpr fun h => by
          rcases (hpqr x).mp h with hq1 | hr1
          · exact hqx hq1
          · simp [hrx] at hr1
        simp [hpxf, hqxf, hrx, ih']
    · have hmq : ∀ y ∈ rest, q y = false := fun y hy => by
        cases hqy : q y
        · rfl
        · have := hq y hqy
          have hxy := hlt_rest y hy
          have hxv : x.val < y.val := hxy
          omega
      have hrestq : rest.filter q = [] := List.filter_eq_nil_iff.mpr fun y hy => by
        simp [hmq y hy]
      have hqxf : q x = false := by
        cases h : q x
        · rfl
        · have := hq x h; omega
      have hxpr : p x = r x := by
        cases hrx : r x
        · exact Bool.eq_false_iff.mpr fun h => by
            rcases (hpqr x).mp h with h1 | h2
            · simp [hqxf] at h1
            · simp [hrx] at h2
        · exact (hpqr x).mpr (Or.inr hrx)
      have hrestpr : rest.filter p = rest.filter r := List.filter_congr fun y hy => by
        rw [Bool.eq_iff_iff, hpqr y]; simp [hmq y hy]
      cases hrx : r x
      · have hpxf : p x = false := by rw [hxpr, hrx]
        simp [hpxf, hqxf, hrx, hrestq, hrestpr]
      · have hpx : p x = true := by rw [hxpr, hrx]
        simp [hpx, hqxf, hrx, hrestq, hrestpr]

private lemma lodaySlice_append {n : ℕ} {l m u : ℕ} (hlm : l ≤ m) (hmu : m ≤ u) :
    lodaySlice (n := n) l u = lodaySlice (n := n) l m ++ lodaySlice (n := n) m u := by
  refine filter_split_of_pairwise (List.finRange n) (pairwise_lt_finRange n) m
    (fun i => decide (l ≤ i.val ∧ i.val < u))
    (fun i => decide (l ≤ i.val ∧ i.val < m))
    (fun i => decide (m ≤ i.val ∧ i.val < u))
    (fun i h => by simp only [decide_eq_true_eq] at h; exact h.2)
    (fun i h => by simp only [decide_eq_true_eq] at h; exact h.1)
    (fun i => by simp only [decide_eq_true_eq]; omega)

private lemma lodaySliceProd_append {A : Type*} [Ring A] {n : ℕ} (a : Fin n → A)
    {l m u : ℕ} (hlm : l ≤ m) (hmu : m ≤ u) :
    lodaySliceProd a l u = lodaySliceProd a l m * lodaySliceProd a m u := by
  simp [lodaySliceProd, lodaySlice_append hlm hmu, List.map_append, List.prod_append]

private lemma lodaySliceProd_flatMap {A : Type*} [Ring A] {m n : ℕ}
    (a : Fin n → A) (f : Fin (m + 1) → Fin (n + 1)) (hf : Monotone f)
    (l u : ℕ) (hl : l ≤ u) (hu : u ≤ m) :
    lodaySliceProd (fun t : Fin m => lodaySliceProd a (f t.castSucc).val (f t.succ).val) l u =
      lodaySliceProd a (f ⟨l, by omega⟩).val (f ⟨u, by omega⟩).val := by
  have hrec : ∀ (d l' : ℕ) (_ : l' + d ≤ m),
      lodaySliceProd (fun t : Fin m => lodaySliceProd a (f t.castSucc).val (f t.succ).val)
        l' (l' + d) =
      lodaySliceProd a (f ⟨l', by omega⟩).val (f ⟨l' + d, by omega⟩).val := by
    intro d
    induction d with
    | zero =>
      intro l' _
      rw [lodaySliceProd_empty _ (Nat.add_zero l').le,
        lodaySliceProd_empty a (hf (Fin.mk_le_mk.mpr (Nat.add_zero l').le))]
    | succ d ih =>
      intro l' hld
      have h1 : l' ≤ l' + d := Nat.le_add_right _ _
      have h2 : l' + d ≤ l' + (d + 1) := Nat.le_succ _
      rw [lodaySliceProd_append _ h1 h2, ih l' (by omega)]
      have hlt : l' + d < m := by omega
      have hs : lodaySliceProd
          (fun t : Fin m => lodaySliceProd a (f t.castSucc).val (f t.succ).val)
          (l' + d) (l' + (d + 1)) =
          lodaySliceProd a (f (⟨l' + d, hlt⟩ : Fin m).castSucc).val
            (f (⟨l' + d, hlt⟩ : Fin m).succ).val :=
        lodaySliceProd_singleton
          (fun t : Fin m => lodaySliceProd a (f t.castSucc).val (f t.succ).val)
          ⟨l' + d, hlt⟩
      rw [hs]
      have hf1 : (f ⟨l', by omega⟩).val ≤ (f ⟨l' + d, by omega⟩).val :=
        hf (Fin.mk_le_mk.mpr (by omega))
      have hf2 : (f ⟨l' + d, by omega⟩).val ≤ (f ⟨l' + (d + 1), by omega⟩).val :=
        hf (Fin.mk_le_mk.mpr (by omega))
      exact (lodaySliceProd_append a hf1 hf2).symm
  have hrew : u = l + (u - l) := by omega
  conv_lhs => rw [hrew]
  have h := hrec (u - l) l (by omega)
  simpa only [← hrew] using h

private lemma lodaySliceProd_update_not_mem {A : Type*} [Ring A] {n : ℕ}
    (a : Fin n → A) {l u : ℕ} {j₀ : Fin n} (hnot : ¬ (l ≤ j₀.val ∧ j₀.val < u)) (x : A) :
    lodaySliceProd (Function.update a j₀ x) l u = lodaySliceProd a l u := by
  dsimp only [lodaySliceProd]
  congr 1; refine List.map_congr_left fun j hj => ?_
  rw [mem_lodaySlice_iff] at hj
  have hne : j ≠ j₀ := fun h => hnot (h ▸ hj)
  exact Function.update_of_ne hne x a

private lemma list_map_update_add {A : Type*} [Ring A] {α : Type*} [DecidableEq α]
    (a : α → A) {xs : List α} (hnd : xs.Nodup) (j₀ : α) (hmem : j₀ ∈ xs) (x y : A) :
    (xs.map (Function.update a j₀ (x + y))).prod =
      (xs.map (Function.update a j₀ x)).prod + (xs.map (Function.update a j₀ y)).prod := by
  induction xs with
  | nil => simp at hmem
  | cons p rest ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.prod_cons]
    by_cases hp : p = j₀
    · subst hp
      have hconst (z : A) : rest.map (Function.update a p z) = rest.map a :=
        List.map_congr_left fun q hq =>
          Function.update_of_ne (fun h => hnd.1 (by subst h; exact hq)) z a
      rw [hconst, hconst, hconst, Function.update_self, Function.update_self,
        Function.update_self, add_mul]
    · have hm : j₀ ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm hp)
      rw [Function.update_of_ne hp, Function.update_of_ne hp, Function.update_of_ne hp,
        ih hnd.2 hm, mul_add]

private lemma list_map_update_smul {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {α : Type*} [DecidableEq α] (a : α → A) {xs : List α} (hnd : xs.Nodup)
    (j₀ : α) (hmem : j₀ ∈ xs) (c : k) (x : A) :
    (xs.map (Function.update a j₀ (c • x))).prod =
      c • (xs.map (Function.update a j₀ x)).prod := by
  induction xs with
  | nil => simp at hmem
  | cons p rest ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.prod_cons]
    by_cases hp : p = j₀
    · subst hp
      have hconst (z : A) : rest.map (Function.update a p z) = rest.map a :=
        List.map_congr_left fun q hq =>
          Function.update_of_ne (fun h => hnd.1 (by subst h; exact hq)) z a
      rw [hconst, hconst, Function.update_self, Function.update_self, smul_mul_assoc]
    · have hm : j₀ ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm hp)
      rw [Function.update_of_ne hp, Function.update_of_ne hp, ih hnd.2 hm, Algebra.mul_smul_comm]

private lemma lodaySliceProd_update_add {A : Type*} [Ring A] {n : ℕ}
    (a : Fin n → A) {l u : ℕ} {j₀ : Fin n} (hmem : l ≤ j₀.val ∧ j₀.val < u) (x y : A) :
    lodaySliceProd (Function.update a j₀ (x + y)) l u =
      lodaySliceProd (Function.update a j₀ x) l u + lodaySliceProd (Function.update a j₀ y) l u :=
  list_map_update_add a (nodup_lodaySlice l u) j₀ ((mem_lodaySlice_iff l u j₀).mpr hmem) x y

private lemma lodaySliceProd_update_smul {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {n : ℕ} (a : Fin n → A) {l u : ℕ} {j₀ : Fin n} (hmem : l ≤ j₀.val ∧ j₀.val < u)
    (c : k) (x : A) :
    lodaySliceProd (Function.update a j₀ (c • x)) l u =
      c • lodaySliceProd (Function.update a j₀ x) l u :=
  list_map_update_smul a (nodup_lodaySlice l u) j₀ ((mem_lodaySlice_iff l u j₀).mpr hmem) c x

private lemma exists_interval_of_monotone {m : ℕ} (f : Fin (m + 1) → ℕ)
    (hf : Monotone f) (v : ℕ) (hlo : f 0 ≤ v) (hhi : v < f (Fin.last m)) :
    ∃ i : Fin m, f i.castSucc ≤ v ∧ v < f i.succ := by
  induction m with
  | zero => simp only [Fin.last_zero] at hhi; omega
  | succ m ih =>
    by_cases hv : v < f 1
    · exact ⟨0, hlo, hv⟩
    · have h1 : f 1 ≤ v := Nat.le_of_not_lt hv
      have hfs : Monotone (fun r : Fin (m + 1) => f r.succ) :=
        fun a b hab => hf (Fin.succ_le_succ_iff.mpr hab)
      have hhi' : v < f (Fin.last m).succ := by simpa [Fin.succ_last] using hhi
      obtain ⟨i, hi1, hi2⟩ := ih (fun r => f r.succ) hfs h1 hhi'
      exact ⟨i.succ, hi1, hi2⟩

end SliceProducts

/-! ### 2. The Simplicial Loday Functor `L(A, M) : Δᵒᵖ ⥤ Mod_k` (Definition 4.3) -/

section SimplicialLoday

universe w

private lemma smul_k_comm_A' {k A M : Type*} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (c : k) (a : A) (m : M) : c • (a • m) = a • (c • m) := by
  rw [← smul_assoc, Algebra.smul_def, Algebra.commutes, mul_smul, algebraMap_smul]

private lemma smul_k_comm_A_op' {k A M : Type*} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
    (c : k) (a : A) (m : M) : c • (MulOpposite.op a • m) = MulOpposite.op a • (c • m) := by
  rw [← smul_assoc]
  have hop : c • MulOpposite.op a = MulOpposite.op a * (c • (1 : Aᵐᵒᵖ)) := by
    rw [Algebra.smul_def, Algebra.commutes, Algebra.algebraMap_eq_smul_one]
  rw [hop, mul_smul, smul_assoc, one_smul]

private lemma tensor_pi_hom_ext' {k M A P : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    [Ring A] [Algebra k A] [AddCommGroup P] [Module k P] {n : ℕ}
    {f g : (M ⊗[k] (⨂[k] (_ : Fin n), A)) →ₗ[k] P}
    (h : ∀ (m : M) (a : Fin n → A), f (m ⊗ₜ[k] (⨂ₜ[k] i, a i)) = g (m ⊗ₜ[k] (⨂ₜ[k] i, a i))) :
    f = g := by
  apply TensorProduct.ext'; intro m x
  change (f.comp (TensorProduct.mk k M _ m)) x = (g.comp (TensorProduct.mk k M _ m)) x
  refine LinearMap.congr_fun (PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)) x
  exact h m a

/-- Base bimodule action `lodayEvalM φ m a = (∏_{r ≥ φ m} a r) • (op (∏_{r < φ 0} a r) • m)`. -/
@[expose] def lodayEvalM {A M : Type*} [Ring A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
    {a b : SimplexCategory} (φ : a ⟶ b) (m : M) (x : Fin b.len → A) : M :=
  lodaySliceProd x (φ.toOrderHom (Fin.last a.len)).val b.len •
    (MulOpposite.op (lodaySliceProd x 0 (φ.toOrderHom 0).val) • m)

/-- Underlying `k`-linear map `(M ⊗ A^{\otimes b.len}) →ₗ[k] (M ⊗ A^{\otimes a.len})` for
`φ : a ⟶ b` in `SimplexCategory`. -/
noncomputable def lodaySimplicialHom (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] {a b : SimplexCategory} (φ : a ⟶ b) :
    (M ⊗[k] (⨂[k] (_ : Fin b.len), A)) →ₗ[k] (M ⊗[k] (⨂[k] (_ : Fin a.len), A)) :=
  TensorProduct.lift
    { toFun := fun m => PiTensorProduct.lift
        { toFun := fun x =>
            lodayEvalM φ m x ⊗ₜ[k]
              (⨂ₜ[k] i : Fin a.len,
                lodaySliceProd x (φ.toOrderHom i.castSucc).val (φ.toOrderHom i.succ).val)
          map_update_add' := fun {dec} x j₀ u v => by
            have hdec : dec = instDecidableEqFin _ := Subsingleton.elim dec _
            subst hdec
            by_cases hjL : j₀.val < (φ.toOrderHom 0).val
            · have hnotM : ∀ i : Fin a.len,
                  ¬ ((φ.toOrderHom i.castSucc).val ≤ j₀.val ∧ j₀.val < (φ.toOrderHom i.succ).val) :=
                fun i h => by
                  have hle : (φ.toOrderHom 0).val ≤ (φ.toOrderHom i.castSucc).val :=
                    φ.toOrderHom.monotone (Fin.zero_le _)
                  omega
              have hnotR : ¬ ((φ.toOrderHom (Fin.last a.len)).val ≤ j₀.val ∧ j₀.val < b.len) :=
                fun h => by
                  have hle : (φ.toOrderHom 0).val ≤ (φ.toOrderHom (Fin.last a.len)).val :=
                    φ.toOrderHom.monotone (Fin.zero_le _)
                  omega
              have hm (i : Fin a.len) (z : A) :
                  lodaySliceProd (Function.update x j₀ z)
                      (φ.toOrderHom i.castSucc).val (φ.toOrderHom i.succ).val =
                    lodaySliceProd x (φ.toOrderHom i.castSucc).val (φ.toOrderHom i.succ).val :=
                lodaySliceProd_update_not_mem x (hnotM i) z
              have hev : lodayEvalM φ m (Function.update x j₀ (u + v)) =
                  lodayEvalM φ m (Function.update x j₀ u) +
                    lodayEvalM φ m (Function.update x j₀ v) := by
                dsimp only [lodayEvalM]
                rw [lodaySliceProd_update_not_mem x hnotR, lodaySliceProd_update_not_mem x hnotR,
                  lodaySliceProd_update_not_mem x hnotR,
                  lodaySliceProd_update_add x ⟨Nat.zero_le _, hjL⟩ u v,
                  MulOpposite.op_add, add_smul, smul_add]
              simp only [hm]; rw [hev, TensorProduct.add_tmul]
            · by_cases hjR : (φ.toOrderHom (Fin.last a.len)).val ≤ j₀.val
              · have hnot0 : ¬ (0 ≤ j₀.val ∧ j₀.val < (φ.toOrderHom 0).val) := fun h => hjL h.2
                have hnotM : ∀ i : Fin a.len,
                    ¬ ((φ.toOrderHom i.castSucc).val ≤ j₀.val ∧
                        j₀.val < (φ.toOrderHom i.succ).val) := fun i h => by
                  have hle : (φ.toOrderHom i.succ).val ≤ (φ.toOrderHom (Fin.last a.len)).val :=
                    φ.toOrderHom.monotone (Fin.le_last _)
                  omega
                have hm (i : Fin a.len) (z : A) :
                    lodaySliceProd (Function.update x j₀ z)
                        (φ.toOrderHom i.castSucc).val (φ.toOrderHom i.succ).val =
                      lodaySliceProd x (φ.toOrderHom i.castSucc).val (φ.toOrderHom i.succ).val :=
                  lodaySliceProd_update_not_mem x (hnotM i) z
                have hev : lodayEvalM φ m (Function.update x j₀ (u + v)) =
                    lodayEvalM φ m (Function.update x j₀ u) +
                      lodayEvalM φ m (Function.update x j₀ v) := by
                  dsimp only [lodayEvalM]
                  rw [lodaySliceProd_update_not_mem x hnot0, lodaySliceProd_update_not_mem x hnot0,
                    lodaySliceProd_update_not_mem x hnot0,
                    lodaySliceProd_update_add x ⟨hjR, j₀.isLt⟩ u v, add_smul]
                simp only [hm]; rw [hev, TensorProduct.add_tmul]
              · have hlo : (φ.toOrderHom 0).val ≤ j₀.val := Nat.le_of_not_lt hjL
                have hhi : j₀.val < (φ.toOrderHom (Fin.last a.len)).val := Nat.lt_of_not_le hjR
                obtain ⟨i₀, hi₀1, hi₀2⟩ := exists_interval_of_monotone
                  (fun t => (φ.toOrderHom t).val)
                  (fun _ _ h => φ.toOrderHom.monotone h) j₀.val hlo hhi
                have hnot0 : ¬ (0 ≤ j₀.val ∧ j₀.val < (φ.toOrderHom 0).val) := fun h => hjL h.2
                have hnotR : ¬ ((φ.toOrderHom (Fin.last a.len)).val ≤ j₀.val ∧ j₀.val < b.len) :=
                  fun h => hjR h.1
                have hev (z : A) : lodayEvalM φ m (Function.update x j₀ z) = lodayEvalM φ m x := by
                  dsimp only [lodayEvalM]
                  rw [lodaySliceProd_update_not_mem x hnotR, lodaySliceProd_update_not_mem x hnot0]
                have hadd := lodaySliceProd_update_add x ⟨hi₀1, hi₀2⟩ u v
                have hfun (z : A) :
                    (fun i : Fin a.len => lodaySliceProd (Function.update x j₀ z)
                        (φ.toOrderHom i.castSucc).val (φ.toOrderHom i.succ).val) =
                      Function.update (fun i : Fin a.len => lodaySliceProd x
                          (φ.toOrderHom i.castSucc).val (φ.toOrderHom i.succ).val) i₀
                        (lodaySliceProd (Function.update x j₀ z)
                          (φ.toOrderHom i₀.castSucc).val (φ.toOrderHom i₀.succ).val) := by
                  ext i; by_cases hi : i = i₀
                  · subst hi; simp
                  · simp only [Function.update_of_ne hi]
                    refine lodaySliceProd_update_not_mem x (fun hmem => hi ?_) z
                    rcases lt_or_gt_of_ne hi with hlt | hgt
                    · have hle : (φ.toOrderHom i.succ).val ≤ (φ.toOrderHom i₀.castSucc).val :=
                        φ.toOrderHom.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
                      omega
                    · have hle : (φ.toOrderHom i₀.succ).val ≤ (φ.toOrderHom i.castSucc).val :=
                        φ.toOrderHom.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
                      omega
                rw [hev, hev, hev, hfun, hfun, hfun, hadd,
                  (PiTensorProduct.tprod k).map_update_add, TensorProduct.tmul_add]
          map_update_smul' := fun {dec} x j₀ c u => by
            have hdec : dec = instDecidableEqFin _ := Subsingleton.elim dec _
            subst hdec
            by_cases hjL : j₀.val < (φ.toOrderHom 0).val
            · have hnotM : ∀ i : Fin a.len,
                  ¬ ((φ.toOrderHom i.castSucc).val ≤ j₀.val ∧ j₀.val < (φ.toOrderHom i.succ).val) :=
                fun i h => by
                  have hle : (φ.toOrderHom 0).val ≤ (φ.toOrderHom i.castSucc).val :=
                    φ.toOrderHom.monotone (Fin.zero_le _)
                  omega
              have hnotR : ¬ ((φ.toOrderHom (Fin.last a.len)).val ≤ j₀.val ∧ j₀.val < b.len) :=
                fun h => by
                  have hle : (φ.toOrderHom 0).val ≤ (φ.toOrderHom (Fin.last a.len)).val :=
                    φ.toOrderHom.monotone (Fin.zero_le _)
                  omega
              have hm (i : Fin a.len) (z : A) :
                  lodaySliceProd (Function.update x j₀ z)
                      (φ.toOrderHom i.castSucc).val (φ.toOrderHom i.succ).val =
                    lodaySliceProd x (φ.toOrderHom i.castSucc).val (φ.toOrderHom i.succ).val :=
                lodaySliceProd_update_not_mem x (hnotM i) z
              have hev : lodayEvalM φ m (Function.update x j₀ (c • u)) =
                  c • lodayEvalM φ m (Function.update x j₀ u) := by
                dsimp only [lodayEvalM]
                rw [lodaySliceProd_update_not_mem x hnotR, lodaySliceProd_update_not_mem x hnotR,
                  lodaySliceProd_update_smul x ⟨Nat.zero_le _, hjL⟩ c u,
                  MulOpposite.op_smul, smul_assoc, ← smul_k_comm_A']
              simp only [hm]; rw [hev, TensorProduct.smul_tmul', RingHom.id_apply]
            · by_cases hjR : (φ.toOrderHom (Fin.last a.len)).val ≤ j₀.val
              · have hnot0 : ¬ (0 ≤ j₀.val ∧ j₀.val < (φ.toOrderHom 0).val) := fun h => hjL h.2
                have hnotM : ∀ i : Fin a.len,
                    ¬ ((φ.toOrderHom i.castSucc).val ≤ j₀.val ∧
                        j₀.val < (φ.toOrderHom i.succ).val) := fun i h => by
                  have hle : (φ.toOrderHom i.succ).val ≤ (φ.toOrderHom (Fin.last a.len)).val :=
                    φ.toOrderHom.monotone (Fin.le_last _)
                  omega
                have hm (i : Fin a.len) (z : A) :
                    lodaySliceProd (Function.update x j₀ z)
                        (φ.toOrderHom i.castSucc).val (φ.toOrderHom i.succ).val =
                      lodaySliceProd x (φ.toOrderHom i.castSucc).val (φ.toOrderHom i.succ).val :=
                  lodaySliceProd_update_not_mem x (hnotM i) z
                have hev : lodayEvalM φ m (Function.update x j₀ (c • u)) =
                    c • lodayEvalM φ m (Function.update x j₀ u) := by
                  dsimp only [lodayEvalM]
                  rw [lodaySliceProd_update_not_mem x hnot0, lodaySliceProd_update_not_mem x hnot0,
                    lodaySliceProd_update_smul x ⟨hjR, j₀.isLt⟩ c u, smul_assoc]
                simp only [hm]; rw [hev, TensorProduct.smul_tmul', RingHom.id_apply]
              · have hlo : (φ.toOrderHom 0).val ≤ j₀.val := Nat.le_of_not_lt hjL
                have hhi : j₀.val < (φ.toOrderHom (Fin.last a.len)).val := Nat.lt_of_not_le hjR
                obtain ⟨i₀, hi₀1, hi₀2⟩ := exists_interval_of_monotone
                  (fun t => (φ.toOrderHom t).val)
                  (fun _ _ h => φ.toOrderHom.monotone h) j₀.val hlo hhi
                have hnot0 : ¬ (0 ≤ j₀.val ∧ j₀.val < (φ.toOrderHom 0).val) := fun h => hjL h.2
                have hnotR : ¬ ((φ.toOrderHom (Fin.last a.len)).val ≤ j₀.val ∧ j₀.val < b.len) :=
                  fun h => hjR h.1
                have hev (z : A) : lodayEvalM φ m (Function.update x j₀ z) = lodayEvalM φ m x := by
                  dsimp only [lodayEvalM]
                  rw [lodaySliceProd_update_not_mem x hnotR, lodaySliceProd_update_not_mem x hnot0]
                have hsmul := lodaySliceProd_update_smul x ⟨hi₀1, hi₀2⟩ c u
                have hfun (z : A) :
                    (fun i : Fin a.len => lodaySliceProd (Function.update x j₀ z)
                        (φ.toOrderHom i.castSucc).val (φ.toOrderHom i.succ).val) =
                      Function.update (fun i : Fin a.len => lodaySliceProd x
                          (φ.toOrderHom i.castSucc).val (φ.toOrderHom i.succ).val) i₀
                        (lodaySliceProd (Function.update x j₀ z)
                          (φ.toOrderHom i₀.castSucc).val (φ.toOrderHom i₀.succ).val) := by
                  ext i; by_cases hi : i = i₀
                  · subst hi; simp
                  · simp only [Function.update_of_ne hi]
                    refine lodaySliceProd_update_not_mem x (fun hmem => hi ?_) z
                    rcases lt_or_gt_of_ne hi with hlt | hgt
                    · have hle : (φ.toOrderHom i.succ).val ≤ (φ.toOrderHom i₀.castSucc).val :=
                        φ.toOrderHom.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
                      omega
                    · have hle : (φ.toOrderHom i₀.succ).val ≤ (φ.toOrderHom i.castSucc).val :=
                        φ.toOrderHom.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
                      omega
                rw [hev, hev, hfun, hfun, hsmul,
                  (PiTensorProduct.tprod k).map_update_smul, TensorProduct.tmul_smul] }
      map_add' := fun m₁ m₂ => by
        apply PiTensorProduct.ext; apply MultilinearMap.ext; intro x
        simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.lift.tprod,
          MultilinearMap.coe_mk, LinearMap.add_apply]
        have hadd : lodayEvalM φ (m₁ + m₂) x = lodayEvalM φ m₁ x + lodayEvalM φ m₂ x := by
          simp [lodayEvalM, smul_add]
        rw [hadd, TensorProduct.add_tmul]
      map_smul' := fun c m => by
        apply PiTensorProduct.ext; apply MultilinearMap.ext; intro x
        simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.lift.tprod,
          MultilinearMap.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
        have hsmul : lodayEvalM φ (c • m) x = c • lodayEvalM φ m x := by
          dsimp only [lodayEvalM]
          rw [← smul_k_comm_A_op', ← smul_k_comm_A']
        rw [hsmul, TensorProduct.smul_tmul'] }

@[simp] theorem lodaySimplicialHom_tmul (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] {a b : SimplexCategory} (φ : a ⟶ b)
    (m : M) (x : Fin b.len → A) :
    lodaySimplicialHom k A M φ (m ⊗ₜ[k] (⨂ₜ[k] i, x i)) =
      lodayEvalM φ m x ⊗ₜ[k]
        (⨂ₜ[k] i : Fin a.len,
          lodaySliceProd x (φ.toOrderHom i.castSucc).val (φ.toOrderHom i.succ).val) := by
  dsimp only [lodaySimplicialHom]; simp

private lemma lodaySimplicialHom_id (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] (a : SimplexCategory) :
    lodaySimplicialHom k A M (𝟙 a) = LinearMap.id := by
  apply tensor_pi_hom_ext'; intro m x
  rw [lodaySimplicialHom_tmul, LinearMap.id_apply]
  have hev : lodayEvalM (𝟙 a) m x = m := by
    dsimp only [lodayEvalM]
    simp only [SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq, Fin.val_last, Fin.val_zero]
    rw [lodaySliceProd_empty x le_rfl, lodaySliceProd_empty x le_rfl, MulOpposite.op_one, one_smul,
      one_smul]
  have hmid : (fun i : Fin a.len => lodaySliceProd x
      ((SimplexCategory.Hom.toOrderHom (𝟙 a)) i.castSucc).val
      ((SimplexCategory.Hom.toOrderHom (𝟙 a)) i.succ).val) = x := by
    ext i
    simp only [SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq, Fin.val_castSucc,
      Fin.val_succ]
    exact lodaySliceProd_singleton x i
  rw [hev, hmid]

private lemma lodaySimplicialHom_comp (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] {a b c : SimplexCategory}
    (φ : a ⟶ b) (ψ : b ⟶ c) :
    lodaySimplicialHom k A M (φ ≫ ψ) =
      (lodaySimplicialHom k A M φ).comp (lodaySimplicialHom k A M ψ) := by
  apply tensor_pi_hom_ext'; intro m x
  rw [LinearMap.comp_apply, lodaySimplicialHom_tmul, lodaySimplicialHom_tmul,
    lodaySimplicialHom_tmul]
  have hψ : Monotone ψ.toOrderHom := ψ.toOrderHom.monotone
  have hL : lodaySliceProd x ((φ ≫ ψ).toOrderHom (Fin.last a.len)).val c.len =
      lodaySliceProd
        (fun t : Fin b.len =>
          lodaySliceProd x (ψ.toOrderHom t.castSucc).val (ψ.toOrderHom t.succ).val)
        (φ.toOrderHom (Fin.last a.len)).val b.len *
      lodaySliceProd x (ψ.toOrderHom (Fin.last b.len)).val c.len := by
    rw [lodaySliceProd_flatMap x ψ.toOrderHom hψ _ b.len (Fin.is_le _) le_rfl]
    change lodaySliceProd x ((φ ≫ ψ).toOrderHom (Fin.last a.len)).val c.len =
      lodaySliceProd x ((φ ≫ ψ).toOrderHom (Fin.last a.len)).val
          (ψ.toOrderHom (Fin.last b.len)).val *
        lodaySliceProd x (ψ.toOrderHom (Fin.last b.len)).val c.len
    have h1 : ((φ ≫ ψ).toOrderHom (Fin.last a.len)).val ≤ (ψ.toOrderHom (Fin.last b.len)).val :=
      hψ (Fin.le_last _)
    have h2 : (ψ.toOrderHom (Fin.last b.len)).val ≤ c.len := Fin.is_le _
    exact lodaySliceProd_append x h1 h2
  have hR : lodaySliceProd x 0 ((φ ≫ ψ).toOrderHom 0).val =
      lodaySliceProd x 0 (ψ.toOrderHom 0).val *
      lodaySliceProd
        (fun t : Fin b.len =>
          lodaySliceProd x (ψ.toOrderHom t.castSucc).val (ψ.toOrderHom t.succ).val)
        0 (φ.toOrderHom 0).val := by
    rw [lodaySliceProd_flatMap x ψ.toOrderHom hψ 0 _ (Nat.zero_le _) (Fin.is_le _)]
    change lodaySliceProd x 0 ((φ ≫ ψ).toOrderHom 0).val =
      lodaySliceProd x 0 (ψ.toOrderHom 0).val *
        lodaySliceProd x (ψ.toOrderHom 0).val ((φ ≫ ψ).toOrderHom 0).val
    have h1 : 0 ≤ (ψ.toOrderHom 0).val := Nat.zero_le _
    have h2 : (ψ.toOrderHom 0).val ≤ ((φ ≫ ψ).toOrderHom 0).val := hψ (Fin.zero_le _)
    exact lodaySliceProd_append x h1 h2
  have hev : lodayEvalM (φ ≫ ψ) m x =
      lodayEvalM φ (lodayEvalM ψ m x)
        (fun t : Fin b.len =>
          lodaySliceProd x (ψ.toOrderHom t.castSucc).val (ψ.toOrderHom t.succ).val) := by
    dsimp only [lodayEvalM]
    rw [hL, hR, mul_smul, MulOpposite.op_mul, mul_smul]
    congr 1; rw [smul_comm]
  have hmid : (fun i : Fin a.len =>
        lodaySliceProd x ((φ ≫ ψ).toOrderHom i.castSucc).val ((φ ≫ ψ).toOrderHom i.succ).val) =
      fun i : Fin a.len =>
        lodaySliceProd
          (fun t : Fin b.len =>
            lodaySliceProd x (ψ.toOrderHom t.castSucc).val (ψ.toOrderHom t.succ).val)
          (φ.toOrderHom i.castSucc).val (φ.toOrderHom i.succ).val := by
    ext i
    rw [lodaySliceProd_flatMap x ψ.toOrderHom hψ _ _
      (φ.toOrderHom.monotone (Fin.castSucc_le_succ i)) (Fin.is_le _)]
    rfl
  rw [hev, hmid]

/-- **Simplicial Loday functor** `L(A, M) : Δᵒᵖ ⥤ Mod_k`. -/
@[expose] noncomputable def lodaySimplicial (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] :
    SimplexCategoryᵒᵖ ⥤ ModuleCat.{w} k where
  obj a := ModuleCat.of k (M ⊗[k] (⨂[k] (_ : Fin a.unop.len), A))
  map f := ModuleCat.ofHom (lodaySimplicialHom k A M f.unop)
  map_id a := by exact ModuleCat.hom_ext (lodaySimplicialHom_id k A M a.unop)
  map_comp f g := by exact ModuleCat.hom_ext (lodaySimplicialHom_comp k A M g.unop f.unop)

theorem lodaySimplicial_map_tmul (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] {a b : SimplexCategory} (φ : a ⟶ b)
    (m : M) (x : Fin b.len → A) :
    (lodaySimplicial k A M).map φ.op (m ⊗ₜ[k] (⨂ₜ[k] i, x i)) =
      lodayEvalM φ m x ⊗ₜ[k]
        (⨂ₜ[k] i : Fin a.len,
          lodaySliceProd x (φ.toOrderHom i.castSucc).val (φ.toOrderHom i.succ).val) :=
  lodaySimplicialHom_tmul k A M φ m x

/-- Face map `∂_0` on `L(A, M)`:
`∂_0(m ⊗ a₁ ⊗ ⋯ ⊗ a_{n+1}) = (m a₁) ⊗ a₂ ⊗ ⋯ ⊗ a_{n+1}`. -/
theorem lodaySimplicial_δ_zero (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] {n : ℕ} (m : M) (a : Fin (n + 1) → A) :
    (lodaySimplicial k A M).map (SimplexCategory.δ (0 : Fin (n + 2))).op
        (m ⊗ₜ[k] (⨂ₜ[k] i, a i)) =
      (MulOpposite.op (a 0) • m) ⊗ₜ[k] (⨂ₜ[k] i : Fin n, a i.succ) := by
  rw [lodaySimplicial_map_tmul]
  have hp0 : (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom 0 = 1 := by
    change Fin.succAbove (0 : Fin (n + 2)) 0 = 1
    simp
  have hpL : (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom (Fin.last n) = Fin.last (n + 1) := by
    change Fin.succAbove (0 : Fin (n + 2)) (Fin.last n) = Fin.last (n + 1)
    simp
  have hev : lodayEvalM (SimplexCategory.δ (0 : Fin (n + 2))) m a = MulOpposite.op (a 0) • m := by
    dsimp only [lodayEvalM]; rw [hp0, hpL]
    simp only [Fin.val_last, Fin.val_one]
    rw [lodaySliceProd_empty a le_rfl, one_smul]
    exact congrArg (fun z => MulOpposite.op z • m)
      (by simpa [Fin.val_zero] using lodaySliceProd_singleton a (0 : Fin (n + 1)))
  have hmid : (fun i : Fin n => lodaySliceProd a
        ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i.castSucc).val
        ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i.succ).val) =
      fun i : Fin n => a i.succ := by
    ext i
    have h1 : ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i.castSucc).val = i.succ.val := by
      change (Fin.succAbove (0 : Fin (n + 2)) i.castSucc).val = i.succ.val
      simp
    have h2 : ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i.succ).val = i.succ.val + 1 := by
      change (Fin.succAbove (0 : Fin (n + 2)) i.succ).val = i.succ.val + 1
      simp
    rw [h1, h2]
    exact lodaySliceProd_singleton a i.succ
  rw [hev, hmid]

/-- Interior face map `∂_{i+1}` (`1 ≤ i + 1 ≤ n`) on `L(A, M)`: multiplies
`a_{i+1}` and `a_{i+2}`. -/
theorem lodaySimplicial_δ_middle (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] {n : ℕ} (i : Fin n) (m : M)
    (a : Fin (n + 1) → A) :
    (lodaySimplicial k A M).map (SimplexCategory.δ i.succ.castSucc).op
        (m ⊗ₜ[k] (⨂ₜ[k] j, a j)) =
      m ⊗ₜ[k] (⨂ₜ[k] j : Fin n,
        if j = i then a i.castSucc * a i.succ else if j < i then a j.castSucc else a j.succ) := by
  rw [lodaySimplicial_map_tmul]
  have hp0 : (SimplexCategory.δ i.succ.castSucc).toOrderHom 0 = 0 := by
    change Fin.succAbove i.succ.castSucc 0 = 0
    exact Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ i.val))
  have hpL : (SimplexCategory.δ i.succ.castSucc).toOrderHom (Fin.last n) = Fin.last (n + 1) := by
    change Fin.succAbove i.succ.castSucc (Fin.last n) = Fin.last (n + 1)
    have hlt : i.succ.castSucc ≤ (Fin.last n).castSucc :=
      Fin.castSucc_le_castSucc_iff.mpr i.succ.le_last
    rw [Fin.succAbove_of_le_castSucc _ _ hlt, Fin.succ_last]
  have hev : lodayEvalM (SimplexCategory.δ i.succ.castSucc) m a = m := by
    dsimp only [lodayEvalM]; rw [hp0, hpL]
    simp only [Fin.val_last, Fin.val_zero]
    rw [lodaySliceProd_empty a le_rfl, lodaySliceProd_empty a le_rfl, MulOpposite.op_one, one_smul,
      one_smul]
  have hmid : (fun j : Fin n => lodaySliceProd a
        ((SimplexCategory.δ i.succ.castSucc).toOrderHom j.castSucc).val
        ((SimplexCategory.δ i.succ.castSucc).toOrderHom j.succ).val) =
      fun j : Fin n =>
        if j = i then a i.castSucc * a i.succ else if j < i then a j.castSucc else a j.succ := by
    ext j
    change lodaySliceProd a (Fin.succAbove i.succ.castSucc j.castSucc).val
        (Fin.succAbove i.succ.castSucc j.succ).val = _
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp only [hlt.ne, ↓reduceIte, hlt]
      have h1 : j.castSucc.castSucc < i.succ.castSucc :=
        Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      have h2 : j.succ.castSucc < i.succ.castSucc :=
        Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
      exact lodaySliceProd_singleton a j.castSucc
    · simp only [↓reduceIte]
      have h1 : j.castSucc.castSucc < j.succ.castSucc :=
        Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      have h2 : j.succ.castSucc ≤ j.succ.castSucc := le_rfl
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
      simp only [Fin.val_castSucc, Fin.val_succ]
      rw [lodaySliceProd_append a (Nat.le_succ _) (Nat.le_succ _)]
      congr 1
      · exact lodaySliceProd_singleton a j.castSucc
      · exact lodaySliceProd_singleton a j.succ
    · simp only [hgt.ne', ↓reduceIte, not_lt_of_gt hgt]
      have h1 : i.succ.castSucc ≤ j.castSucc.castSucc :=
        Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      have h2 : i.succ.castSucc ≤ j.succ.castSucc :=
        Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
      exact lodaySliceProd_singleton a j.succ
  rw [hev, hmid]

/-- Last face map `∂_{n+1}` on `L(A, M)`:
`∂_{n+1}(m ⊗ a₁ ⊗ ⋯ ⊗ a_{n+1}) = (a_{n+1} m) ⊗ a₁ ⊗ ⋯ ⊗ a_n`. -/
theorem lodaySimplicial_δ_last (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] {n : ℕ} (m : M) (a : Fin (n + 1) → A) :
    (lodaySimplicial k A M).map (SimplexCategory.δ (Fin.last (n + 1))).op
        (m ⊗ₜ[k] (⨂ₜ[k] i, a i)) =
      (a (Fin.last n) • m) ⊗ₜ[k] (⨂ₜ[k] i : Fin n, a i.castSucc) := by
  rw [lodaySimplicial_map_tmul]
  have hp0 : (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom 0 = 0 := by
    change Fin.succAbove (Fin.last (n + 1)) 0 = 0
    simp
  have hpL : (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom (Fin.last n) =
      (Fin.last n).castSucc := by
    change Fin.succAbove (Fin.last (n + 1)) (Fin.last n) = (Fin.last n).castSucc
    exact Fin.succAbove_last_apply _
  have hev : lodayEvalM (SimplexCategory.δ (Fin.last (n + 1))) m a = a (Fin.last n) • m := by
    dsimp only [lodayEvalM]; rw [hp0, hpL]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero]
    rw [lodaySliceProd_empty a le_rfl, MulOpposite.op_one, one_smul]
    exact congrArg (· • m) (by simpa [Fin.val_last] using lodaySliceProd_singleton a (Fin.last n))
  have hmid : (fun i : Fin n => lodaySliceProd a
        ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom i.castSucc).val
        ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom i.succ).val) =
      fun i : Fin n => a i.castSucc := by
    ext i
    change lodaySliceProd a (Fin.succAbove (Fin.last (n + 1)) i.castSucc).val
        (Fin.succAbove (Fin.last (n + 1)) i.succ).val = a i.castSucc
    rw [Fin.succAbove_last_apply, Fin.succAbove_last_apply]
    simpa [Fin.val_castSucc] using lodaySliceProd_singleton a i.castSucc
  rw [hev, hmid]

/-- Degeneracy map `s_j` on `L(A, M)`: inserts `1_A` at position `j`. -/
theorem lodaySimplicial_σ (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] {n : ℕ} (j : Fin (n + 1)) (m : M)
    (a : Fin n → A) :
    (lodaySimplicial k A M).map (SimplexCategory.σ j).op (m ⊗ₜ[k] (⨂ₜ[k] i, a i)) =
      m ⊗ₜ[k] (⨂ₜ[k] i : Fin (n + 1), j.insertNth (α := fun _ => A) (1 : A) a i) := by
  rw [lodaySimplicial_map_tmul]
  have hp0 : (SimplexCategory.σ j).toOrderHom 0 = 0 := by
    change Fin.predAbove j 0 = 0
    exact Fin.predAbove_castSucc_of_le j 0 (Fin.zero_le _)
  have hpL : (SimplexCategory.σ j).toOrderHom (Fin.last (n + 1)) = Fin.last n := by
    change Fin.predAbove j (Fin.last (n + 1)) = Fin.last n
    rw [← Fin.succ_last]
    exact Fin.predAbove_succ_of_le j (Fin.last n) j.le_last
  have hev : lodayEvalM (SimplexCategory.σ j) m a = m := by
    dsimp only [lodayEvalM]; rw [hp0, hpL]
    simp only [Fin.val_last, Fin.val_zero]
    rw [lodaySliceProd_empty a le_rfl, lodaySliceProd_empty a le_rfl, MulOpposite.op_one, one_smul,
      one_smul]
  have hmid : (fun i : Fin (n + 1) => lodaySliceProd a
        ((SimplexCategory.σ j).toOrderHom i.castSucc).val
        ((SimplexCategory.σ j).toOrderHom i.succ).val) =
      fun i : Fin (n + 1) => j.insertNth (α := fun _ => A) (1 : A) a i := by
    ext i
    change lodaySliceProd a (Fin.predAbove j i.castSucc).val (Fin.predAbove j i.succ).val =
      j.insertNth (α := fun _ => A) (1 : A) a i
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hc : (j.predAbove i.castSucc).val = i.val := by
        rw [Fin.predAbove_of_le_castSucc j i.castSucc (Fin.mk_le_mk.mpr hlt.le)]; rfl
      have hs : (j.predAbove i.succ).val = i.val + 1 := by
        rw [Fin.predAbove_of_le_castSucc j i.succ (Fin.mk_le_mk.mpr hlt)]; rfl
      rw [hc, hs, Fin.insertNth_apply_below hlt]
      have hsing := lodaySliceProd_singleton a (i.castPred (Fin.ne_last_of_lt hlt))
      simpa using hsing
    · rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self, lodaySliceProd_empty a le_rfl,
        Fin.insertNth_apply_same]
    · have h1 : j < i := hgt
      have hc : (j.predAbove i.castSucc).val = i.val - 1 := by
        rw [Fin.predAbove_of_castSucc_lt j i.castSucc (Fin.mk_lt_mk.mpr hgt)]; rfl
      have hs : (j.predAbove i.succ).val = i.val := by
        rw [Fin.predAbove_of_castSucc_lt j i.succ (Fin.mk_lt_mk.mpr (by omega))]
        change i.val + 1 - 1 = i.val; omega
      have hpos : 0 < i.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
      have hsub : i.val - 1 + 1 = i.val := Nat.sub_add_cancel hpos
      rw [hc, hs, Fin.insertNth_apply_above h1]
      have hsing := lodaySliceProd_singleton a (i.pred (Fin.ne_zero_of_lt hgt))
      simpa [Fin.val_pred, hsub] using hsing
  rw [hev, hmid]

/-- Degeneracy `s_0` on `L(A, M)`: inserts `1_A` before `a_1`. -/
theorem lodaySimplicial_σ_zero (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] {n : ℕ} (m : M) (a : Fin n → A) :
    (lodaySimplicial k A M).map (SimplexCategory.σ (0 : Fin (n + 1))).op
        (m ⊗ₜ[k] (⨂ₜ[k] i, a i)) =
      m ⊗ₜ[k] (⨂ₜ[k] i : Fin (n + 1), Fin.cases (1 : A) a i) := by
  rw [lodaySimplicial_σ]
  congr 2; ext i; cases i using Fin.cases with
  | zero => simp [Fin.insertNth_apply_same]
  | succ i' => simp

end SimplicialLoday

/-! ### 3. The Reflexive Loday Functor `L(A, M) : ΔRᵒᵖ ⥤ Mod_k` (Definition 4.4) -/

section ReflexiveLoday

universe w

/-- Order-reversing `k`-linear involution `r_{n+1}(m ⊗ a₁ ⊗ ⋯ ⊗ aₙ) = m* ⊗ aₙ* ⊗ ⋯ ⊗ a₁*`. -/
noncomputable def lodayReflHom (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [StarAddMonoid M] [InvolutiveBimodule A M] (n : ℕ) :
    (M ⊗[k] (⨂[k] (_ : Fin n), A)) →ₗ[k] (M ⊗[k] (⨂[k] (_ : Fin n), A)) :=
  TensorProduct.lift
    { toFun := fun m => PiTensorProduct.lift
        { toFun := fun a => star m ⊗ₜ[k] (⨂ₜ[k] i : Fin n, star (a i.rev))
          map_update_add' := fun {dec} a j₀ x y => by
            have hdec : dec = instDecidableEqFin _ := Subsingleton.elim dec _
            subst hdec
            have hup (z : A) : (fun i : Fin n => star (Function.update a j₀ z i.rev)) =
                Function.update (fun i : Fin n => star (a i.rev)) j₀.rev (star z) := by
              ext i; by_cases hi : i = j₀.rev
              · subst hi; simp
              · have hne : i.rev ≠ j₀ := fun h => hi (by rw [← h, Fin.rev_rev])
                simp [Function.update_of_ne hi, Function.update_of_ne hne]
            rw [hup, hup, hup, star_add, (PiTensorProduct.tprod k).map_update_add,
              TensorProduct.tmul_add]
          map_update_smul' := fun {dec} a j₀ c x => by
            have hdec : dec = instDecidableEqFin _ := Subsingleton.elim dec _
            subst hdec
            have hup (z : A) : (fun i : Fin n => star (Function.update a j₀ z i.rev)) =
                Function.update (fun i : Fin n => star (a i.rev)) j₀.rev (star z) := by
              ext i; by_cases hi : i = j₀.rev
              · subst hi; simp
              · have hne : i.rev ≠ j₀ := fun h => hi (by rw [← h, Fin.rev_rev])
                simp [Function.update_of_ne hi, Function.update_of_ne hne]
            rw [hup, hup, InvolutiveAlgebra.star_smul k,
              (PiTensorProduct.tprod k).map_update_smul, TensorProduct.tmul_smul] }
      map_add' := fun m₁ m₂ => by
        apply PiTensorProduct.ext; apply MultilinearMap.ext; intro a
        simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.lift.tprod,
          MultilinearMap.coe_mk, LinearMap.add_apply, star_add, TensorProduct.add_tmul]
      map_smul' := fun c m => by
        apply PiTensorProduct.ext; apply MultilinearMap.ext; intro a
        simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.lift.tprod,
          MultilinearMap.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          InvolutiveBimodule.star_k_smul A, TensorProduct.smul_tmul'] }

@[simp] theorem lodayReflHom_tmul (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [StarAddMonoid M] [InvolutiveBimodule A M] {n : ℕ} (m : M) (a : Fin n → A) :
    lodayReflHom k A M n (m ⊗ₜ[k] (⨂ₜ[k] i, a i)) =
      star m ⊗ₜ[k] (⨂ₜ[k] i : Fin n, star (a i.rev)) := by
  dsimp only [lodayReflHom]; simp

private lemma lodayReflHom_comp_lodayReflHom (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [StarAddMonoid M] [InvolutiveBimodule A M] (n : ℕ) :
    (lodayReflHom k A M n).comp (lodayReflHom k A M n) = LinearMap.id := by
  apply tensor_pi_hom_ext'; intro m a
  simp only [LinearMap.comp_apply, lodayReflHom_tmul, star_star, Fin.rev_rev, LinearMap.id_apply]

private lemma lodaySliceProd_star_rev {A : Type*} [Ring A] [StarRing A] {n : ℕ}
    (a : Fin n → A) (l u : ℕ) (hl : l ≤ u) (hu : u ≤ n) :
    star (lodaySliceProd a l u) =
      lodaySliceProd (fun i : Fin n => star (a i.rev)) (n - u) (n - l) := by
  have hrec : ∀ (d l' : ℕ) (_ : l' + d ≤ n),
      star (lodaySliceProd a l' (l' + d)) =
        lodaySliceProd (fun i : Fin n => star (a i.rev)) (n - (l' + d)) (n - l') := by
    intro d
    induction d with
    | zero =>
      intro l' _
      simp [lodaySliceProd_empty _ le_rfl]
    | succ d ih =>
      intro l' hld
      have h1 : l' ≤ l' + d := Nat.le_add_right _ _
      have h2 : l' + d ≤ l' + (d + 1) := Nat.le_succ _
      rw [lodaySliceProd_append a h1 h2, star_mul, ih l' (by omega)]
      have hlt : l' + d < n := by omega
      have hs : star (lodaySliceProd a (l' + d) (l' + (d + 1))) =
          lodaySliceProd (fun i : Fin n => star (a i.rev))
            (n - (l' + (d + 1))) (n - (l' + d)) := by
        have hsing : lodaySliceProd a (l' + d) (l' + (d + 1)) = a ⟨l' + d, hlt⟩ := by
          rw [← Nat.add_assoc]; exact lodaySliceProd_singleton a ⟨l' + d, hlt⟩
        rw [hsing]
        have hlt' : n - (l' + d + 1) < n := by omega
        let j : Fin n := ⟨n - (l' + (d + 1)), hlt'⟩
        have hjrev : j.rev = ⟨l' + d, hlt⟩ := Fin.ext (by simp [j, Fin.val_rev]; omega)
        have hj1 : j.val + 1 = n - (l' + d) := by simp [j]; omega
        rw [← hj1]
        change star (a ⟨l' + d, hlt⟩) =
          lodaySliceProd (fun i : Fin n => star (a i.rev)) j.val (j.val + 1)
        rw [lodaySliceProd_singleton, hjrev]
      rw [hs]
      exact (lodaySliceProd_append _ (by omega : n - (l' + (d + 1)) ≤ n - (l' + d))
        (by omega : n - (l' + d) ≤ n - l')).symm
  have hrew : u = l + (u - l) := by omega
  conv_lhs => rw [hrew]
  simpa only [← hrew] using hrec (u - l) l (by omega)

private lemma lodayReflHom_nat_rev (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [StarAddMonoid M] [InvolutiveBimodule A M] {a b : SimplexCategory} (φ : a ⟶ b) :
    (lodayReflHom k A M a.len).comp (lodaySimplicialHom k A M φ) =
      (lodaySimplicialHom k A M (SimplexCategory.rev.map φ)).comp (lodayReflHom k A M b.len) := by
  apply tensor_pi_hom_ext'; intro m x
  simp only [LinearMap.comp_apply, lodaySimplicialHom_tmul, lodayReflHom_tmul]
  have hev : star (lodayEvalM φ m x) =
      lodayEvalM (SimplexCategory.rev.map φ) (star m) (fun i => star (x i.rev)) := by
    dsimp only [lodayEvalM]
    rw [InvolutiveBimodule.star_smul_bimodule]
    simp only [SimplexCategory.rev_obj, SimplexCategory.rev_map_apply, Fin.rev_last, Fin.rev_zero,
      Fin.val_rev, Nat.succ_sub_succ_eq_sub]
    rw [lodaySliceProd_star_rev x 0 (φ.toOrderHom 0).val (Nat.zero_le _) (Fin.is_le _),
      lodaySliceProd_star_rev x (φ.toOrderHom (Fin.last a.len)).val b.len
        (Fin.is_le _) le_rfl, Nat.sub_zero, Nat.sub_self]
  have hmid : (fun i : Fin a.len => star (lodaySliceProd x
        (φ.toOrderHom i.rev.castSucc).val (φ.toOrderHom i.rev.succ).val)) =
      fun i : Fin a.len => lodaySliceProd (fun j => star (x j.rev))
        ((SimplexCategory.rev.map φ).toOrderHom i.castSucc).val
        ((SimplexCategory.rev.map φ).toOrderHom i.succ).val := by
    ext i
    rw [lodaySliceProd_star_rev x _ _
      (φ.toOrderHom.monotone (Fin.castSucc_le_succ i.rev)) (Fin.is_le _)]
    simp only [SimplexCategory.rev_obj, SimplexCategory.rev_map_apply, Fin.rev_castSucc,
      Fin.rev_succ, Fin.val_rev, Nat.succ_sub_succ_eq_sub]
  rw [hev, hmid]
  exact (lodaySimplicialHom_tmul k A M (SimplexCategory.rev.map φ) (star m)
    (fun i => star (x i.rev))).symm

/-- **Reflexive Loday functor** `L(A, M) : ΔRᵒᵖ ⥤ Mod_k`. -/
@[expose] noncomputable def lodayReflexive (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [StarAddMonoid M] [InvolutiveBimodule A M] :
    ReflexiveCategoryᵒᵖ ⥤ ModuleCat.{w} k where
  obj X := ModuleCat.of k (M ⊗[k] (⨂[k] (_ : Fin X.unop.len), A))
  map f := ModuleCat.ofHom
    ((if f.unop.reflect then lodayReflHom k A M _ else LinearMap.id).comp
      (lodaySimplicialHom k A M f.unop.simplex))
  map_id X := by exact ModuleCat.hom_ext (by
    change (LinearMap.id).comp (lodaySimplicialHom k A M (𝟙 ⦋X.unop.len⦌)) = LinearMap.id
    rw [lodaySimplicialHom_id, LinearMap.id_comp])
  map_comp {X Y Z} f g := by exact ModuleCat.hom_ext (by
    change (if (g.unop ≫ f.unop).reflect then lodayReflHom k A M _ else LinearMap.id).comp
        (lodaySimplicialHom k A M (g.unop ≫ f.unop).simplex) =
      ((if g.unop.reflect then lodayReflHom k A M _ else LinearMap.id).comp
          (lodaySimplicialHom k A M g.unop.simplex)).comp
        ((if f.unop.reflect then lodayReflHom k A M _ else LinearMap.id).comp
          (lodaySimplicialHom k A M f.unop.simplex))
    rw [ReflexiveCategory.comp_reflect, ReflexiveCategory.comp_simplex]
    cases hf : f.unop.reflect <;> cases hg : g.unop.reflect <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, LinearMap.id_comp, lodaySimplicialHom_comp]
    · simp only [LinearMap.comp_assoc]
    · have hrev : SimplexCategory.rev.map (SimplexCategory.rev.map g.unop.simplex) =
          g.unop.simplex := by
        ext i; simp
      have hnat := lodayReflHom_nat_rev (k := k) (A := A) (M := M)
        (SimplexCategory.rev.map g.unop.simplex)
      simp only [SimplexCategory.rev_obj, SimplexCategory.len_mk] at hnat
      rw [hrev] at hnat
      apply LinearMap.ext; intro v; simp only [LinearMap.comp_apply]
      rw [← LinearMap.comp_apply (lodayReflHom k A M _), hnat]; rfl
    · rw [lodayReflHom_nat_rev (k := k) (A := A) (M := M) g.unop.simplex]
      apply LinearMap.ext; intro v; simp only [LinearMap.comp_apply]
      rw [← LinearMap.comp_apply (lodayReflHom k A M _) (lodayReflHom k A M _),
        lodayReflHom_comp_lodayReflHom, LinearMap.id_apply])

/-- Restricting the reflexive Loday functor along `Δᵒᵖ ⥤ ΔRᵒᵖ` recovers `lodaySimplicial`. -/
theorem lodayReflexive_toReflexive (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [StarAddMonoid M] [InvolutiveBimodule A M] :
    ReflexiveCategory.toReflexive.op ⋙ lodayReflexive k A M = lodaySimplicial k A M :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun {X Y} f => by
    apply ModuleCat.hom_ext
    change ModuleCat.Hom.hom (𝟙 _ ≫ (lodayReflexive k A M).map
        (ReflexiveCategory.toReflexive.op.map f) ≫ 𝟙 _) =
      lodaySimplicialHom k A M f.unop
    simp only [Category.id_comp, Category.comp_id]
    change ((if false then lodayReflHom k A M _ else LinearMap.id).comp
        (lodaySimplicialHom k A M f.unop)) = lodaySimplicialHom k A M f.unop
    simp

/-- Action of the reflection generator `r_{n+1}` on `L(A, M)`. -/
theorem lodayReflexive_refl (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [StarAddMonoid M] [InvolutiveBimodule A M] (n : ℕ) (m : M) (a : Fin n → A) :
    (lodayReflexive k A M).map (ReflexiveCategory.refl n).hom.op (m ⊗ₜ[k] (⨂ₜ[k] i, a i)) =
      star m ⊗ₜ[k] (⨂ₜ[k] i : Fin n, star (a i.rev)) := by
  change ((lodayReflHom k A M n).comp (lodaySimplicialHom k A M (𝟙 ⦋n⦌)))
    (m ⊗ₜ[k] (⨂ₜ[k] i, a i)) = _
  rw [lodaySimplicialHom_id, LinearMap.comp_id, lodayReflHom_tmul]

/-- **Reflexive homology of an involutive algebra `A` with coefficients in `M`**:
`HR_n(A, M) = Tor_n^{ΔRᵒᵖ}(k*, L(A, M))`. -/
@[expose] noncomputable def reflexiveHomologyAlg (k A M : Type w) [CommRing k]
    [Ring A] [Algebra k A] [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M]
    [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M]
    [IsScalarTower k Aᵐᵒᵖ M] [StarAddMonoid M] [InvolutiveBimodule A M] (n : ℕ) :
    ModuleCat.{w} k :=
  reflexiveHomology.{w} k n (lodayReflexive.{w} k A M)

end ReflexiveLoday

end Papers.arxiv_2401_12884
