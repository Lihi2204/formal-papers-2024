module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Convex hull lattices point
   generated", arXiv:2407.17210, https://arxiv.org/abs/2407.17210. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17210.PlanarFamilies

import TauCeti.Analysis.Convex.Join

/-!
# Configuration-Equivalence Invariance of Planar Configuration Families

Formalization of configuration-equivalence invariance (`ConfigEquiv`) for the five Section 4 planar
configuration classes ($L_n$, $T_n$, $D_{p,q}$, $I_{p,q}$, $S_6$) and reusable strict-chain /
affine-equivalence transfer lemmas from Carles Cardó, *Convex hull lattices point generated*
(`arXiv:2407.17210v1`).

## Main declarations

* `affineEquivConfigIso`: configuration isomorphism induced by an ambient affine equivalence.
* `ConfigEquiv.isLinearConfig`, `ConfigEquiv.isTriangularConfig`,
  `ConfigEquiv.isDiamondConfig`, `ConfigEquiv.isSubdiamondConfig`,
  `ConfigEquiv.isSporadicConfig`: configuration-equivalence invariance of the five classes.
-/

public section

namespace Papers.arxiv_2407_17210

open Set

/-! ### Affine equivalences, strict-chain bijections, and 2D geometry helpers -/

section TransferHelpers

private lemma image_val_preimage_sub {E : Type*} {X S : Set E} (hS : S ⊆ X) :
    Subtype.val '' (Subtype.val ⁻¹' S : Set X) = S := by
  ext z; exact ⟨fun ⟨_, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ⟨⟨z, hS hz⟩, hz, rfl⟩⟩

private lemma configIso_collinear_image {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F} (f : ConfigIso X Y)
    {S : Set E} (hS : S ⊆ X) :
    Collinear ℝ ((fun x : X ↦ (f x).1) '' (Subtype.val ⁻¹' S)) ↔ Collinear ℝ S := by
  rw [← image_image, f.collinear_iff, image_val_preimage_sub hS]

private lemma configIso_collinear_triple {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F} (f : ConfigIso X Y) {a b c : X} :
    Collinear ℝ ({(f a).1, (f b).1, (f c).1} : Set F) ↔
      Collinear ℝ ({a.1, b.1, c.1} : Set E) := by
  simpa only [image_insert_eq, image_singleton] using f.collinear_iff ({a, b, c} : Set X)

private lemma sbtw_of_mem_openSegment_ne {a b c : EuclideanPlane} (hab : a ≠ b)
    (hc : c ∈ openSegment ℝ a b) : Sbtw ℝ a c b :=
  sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨openSegment_eq_image_lineMap ℝ a b ▸ hc, hab⟩

private lemma notMem_affineSpan_pair_of_not_collinear {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hcol : Collinear ℝ S) {p q : E} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    {u : E} (hnc : ¬ Collinear ℝ (insert u S)) : u ∉ affineSpan ℝ ({p, q} : Set E) := by
  intro hu
  have hsp := (hcol.affineSpan_eq_of_ne hp hq hpq).symm
  refine hnc ((collinear_affineSpan_pair p q).subset fun x hx ↦ ?_)
  rcases hx with rfl | hx <;> [exact hu; exact hsp ▸ subset_affineSpan ℝ _ hx]

private lemma linearMap_sub_lineMap (ℓ : EuclideanPlane →ₗ[ℝ] ℝ) (a u₀ u₁ : EuclideanPlane)
    (t : ℝ) :
    ℓ ((1 - t) • u₀ + t • u₁ - a) = (1 - t) * ℓ (u₀ - a) + t * ℓ (u₁ - a) := by
  have hsub : (1 - t) • u₀ + t • u₁ - a = (1 - t) • (u₀ - a) + t • (u₁ - a) := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, sub_add_cancel, one_smul]
  simp only [hsub, map_add, map_smul, smul_eq_mul]

/-- Configuration isomorphism induced by an ambient affine equivalence mapping `X` onto `Y`. -/
def affineEquivConfigIso {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ᵃ[ℝ] F) {X : Set E} {Y : Set F}
    (he : e '' X = Y) : ConfigIso X Y :=
  let eqv : X ≃ Y :=
    { toFun := fun x ↦ ⟨e x.1, he ▸ ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        obtain ⟨x, hx, hxy⟩ := (he ▸ y.2 : y.1 ∈ e '' X)
        rwa [← hxy, e.symm_apply_apply]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  { toEquiv := eqv
    map_rchOperator' := fun A ↦ by
      have himg : Subtype.val '' (eqv '' A) = e '' (Subtype.val '' A) := by
        ext z; simp only [mem_image]; constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨eqv x, ⟨x, hx, rfl⟩, rfl⟩
      have himg_conv : e '' convexHull ℝ (Subtype.val '' A) =
          convexHull ℝ (e '' (Subtype.val '' A)) := by
        simpa [AffineEquiv.coe_toAffineMap] using e.toAffineMap.image_convexHull (Subtype.val '' A)
      ext y; simp only [mem_image, mem_rchOperator_iff]; rw [himg, ← himg_conv]
      constructor
      · rintro ⟨x, hx, hxy⟩; exact ⟨x.1, hx, congrArg Subtype.val hxy⟩
      · rintro ⟨u, hu, huy⟩
        obtain ⟨x₀, hx₀, hxy⟩ := (he ▸ y.2 : y.1 ∈ e '' X)
        have hx₀' : u = x₀ := by rw [← e.symm_apply_apply u, huy, ← hxy, e.symm_apply_apply]
        exact ⟨⟨u, hx₀' ▸ hx₀⟩, hu, Subtype.ext huy⟩ }

@[simp]
lemma affineEquivConfigIso_apply {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ᵃ[ℝ] F) {X : Set E} {Y : Set F}
    (he : e '' X = Y) (x : X) : (affineEquivConfigIso e he x).1 = e x.1 := by
  delta affineEquivConfigIso; rfl

private lemma strictMono_equiv_fin_eq_id {n : ℕ} (e : Fin n ≃ Fin n) (he : StrictMono e) :
    ∀ i, e i = i := by
  have hle (f : Fin n → Fin n) (hf : StrictMono f) (k : ℕ) : ∀ hk : k < n, k ≤ (f ⟨k, hk⟩).1 := by
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk; exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk))
        (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))))
  have he_symm : StrictMono e.symm := fun a b hab ↦ by
    by_contra hnot
    rcases lt_or_eq_of_le (not_lt.mp hnot) with hlt | heq
    · exact (lt_asymm hab (by simpa using he hlt)).elim
    · exact hab.ne (e.symm.injective heq).symm
  intro i
  exact Fin.ext (le_antisymm (by simpa using hle e.symm he_symm (e i).1 (e i).2) (hle e he i.1 i.2))

lemma sbtw_chain_equiv_eq_id_or_rev {n : ℕ} (hn : 2 ≤ n) (e : Fin n ≃ Fin n)
    (hsbtw : ∀ i j k : Fin n,
      ((i < j ∧ j < k) ∨ (k < j ∧ j < i)) ↔
        ((e i < e j ∧ e j < e k) ∨ (e k < e j ∧ e j < e i))) :
    (∀ i, e i = i) ∨ (∀ i : Fin n, e i = Fin.rev i) := by
  have hstrict (g : Fin n ≃ Fin n)
      (hg_sbtw : ∀ i j k : Fin n,
        ((i < j ∧ j < k) ∨ (k < j ∧ j < i)) ↔
          ((g i < g j ∧ g j < g k) ∨ (g k < g j ∧ g j < g i)))
      (hg01 : g ⟨0, by omega⟩ < g ⟨1, by omega⟩) : ∀ i, g i = i := by
    have hstep : ∀ k (hk : k < n), 1 ≤ k →
        g ⟨0, by omega⟩ < g ⟨k, hk⟩ ∧
          ∀ j (hj : j < k), g ⟨j, lt_trans hj hk⟩ < g ⟨k, hk⟩ := by
      intro k; induction k with
      | zero => intro _ h1; omega
      | succ k ih =>
        intro hk _
        rcases eq_or_ne k 0 with rfl | hk0
        · exact ⟨hg01, fun j hj ↦ by obtain rfl : j = 0 := (by omega); exact hg01⟩
        · have hk' : k < n := Nat.lt_of_succ_lt hk
          obtain ⟨h0k, hprev⟩ := ih hk' (by omega)
          have hkk1 : g ⟨k, hk'⟩ < g ⟨k + 1, hk⟩ := by
            rcases (hg_sbtw ⟨0, by omega⟩ ⟨k, hk'⟩ ⟨k + 1, hk⟩).mp
              (Or.inl ⟨Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)⟩) with
              ⟨_, h2⟩ | ⟨_, h2⟩
            · exact h2
            · exact absurd h0k (lt_asymm h2)
          refine ⟨h0k.trans hkk1, fun j hj ↦ ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
          · exact (hprev j hjk).trans hkk1
          · exact hkk1
    exact strictMono_equiv_fin_eq_id g fun a b hab ↦ (hstep b.1 b.2 (by omega)).2 a.1 hab
  rcases lt_or_gt_of_ne (fun heq ↦ absurd (Fin.mk.inj (e.injective heq)) (by omega) :
      e ⟨0, by omega⟩ ≠ e ⟨1, by omega⟩) with hlt | hgt
  · exact Or.inl (hstrict e hsbtw hlt)
  · right
    let revEquiv : Fin n ≃ Fin n := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
    let e' : Fin n ≃ Fin n := e.trans revEquiv
    have he'_sbtw : ∀ i j k : Fin n,
        ((i < j ∧ j < k) ∨ (k < j ∧ j < i)) ↔
          ((e' i < e' j ∧ e' j < e' k) ∨ (e' k < e' j ∧ e' j < e' i)) := by
      intro i j k; rw [hsbtw i j k]
      simp only [e', revEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Fin.rev_lt_rev]; tauto
    have hrev := hstrict e' he'_sbtw (by simpa [e', revEquiv, Fin.rev_lt_rev] using hgt)
    intro i; simpa [e', revEquiv] using congrArg Fin.rev (hrev i)

lemma isStrictCollinearChain_of_configIso {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NoZeroSMulDivisors ℝ E] [AddCommGroup F] [Module ℝ F] [NoZeroSMulDivisors ℝ F]
    [Nontrivial F] {X : Set E} {Y : Set F} (f : ConfigIso X Y) {n : ℕ}
    {a : Fin n → E} (ha : IsStrictCollinearChain a) (haX : range a ⊆ X) :
    IsStrictCollinearChain (fun i ↦ (f ⟨a i, haX ⟨i, rfl⟩⟩).1) := by
  let b : Fin n → F := fun i ↦ (f ⟨a i, haX ⟨i, rfl⟩⟩).1
  rw [isStrictCollinearChain_iff]
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    obtain ⟨v, hv⟩ := exists_ne (0 : F)
    exact ⟨0, v, Fin.elim0, hv, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : F)
    exact ⟨b 0, v, fun _ ↦ 0, hv, fun i j hij ↦ absurd (Fin.ext (by omega)) hij.ne,
      fun i ↦ by fin_cases i; simp [b]⟩
  · let i0 : Fin n := ⟨0, by omega⟩; let iN : Fin n := ⟨n - 1, by omega⟩
    have hbi0N : b i0 ≠ b iN := fun heq ↦ (Fin.mk_lt_mk.mpr (by omega) : i0 < iN).ne <|
      ha.injective (Subtype.mk.inj (EquivLike.injective f (Subtype.ext heq)))
    let p₀ := b i0; let v := b iN - b i0
    have hv : v ≠ 0 := sub_ne_zero.mpr hbi0N.symm
    have hcol_b : Collinear ℝ (range b) := by
      have hrb : range b = (fun x : X ↦ (f x).1) '' (Subtype.val ⁻¹' range a) := by
        ext y; simp only [mem_image, mem_preimage, mem_range]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨a i, haX ⟨i, rfl⟩⟩, ⟨i, rfl⟩, hi⟩,
          fun ⟨x, ⟨i, hi⟩, hy⟩ ↦ ⟨i, (congrArg (fun u : X ↦ (f u).1) (Subtype.ext hi)).trans hy⟩⟩
      rw [hrb, configIso_collinear_image f haX]; exact ha.collinear_range
    have hex_t (i : Fin n) : ∃ r : ℝ, b i = p₀ + r • v := by
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
        (hcol_b.mem_affineSpan_of_mem_of_ne (mem_range_self i0) (mem_range_self iN)
          (mem_range_self i) hbi0N)
      refine ⟨r, hr.symm.trans ?_⟩
      rw [AffineMap.lineMap_apply_module, sub_smul, one_smul, smul_sub]; dsimp [p₀, v]; abel
    let t : Fin n → ℝ := fun i ↦ (hex_t i).choose
    have ht_eq (i) : b i = p₀ + t i • v := (hex_t i).choose_spec
    have ht0 : t i0 = 0 := line_coord_unique hv <| by rw [← ht_eq i0, zero_smul, add_zero]
    have htN : t iN = 1 := line_coord_unique hv <| by
      rw [← ht_eq iN, one_smul]; dsimp [p₀, v]; abel
    obtain ⟨p₁, v₁, ta, hv₁, hta, ha_eq⟩ := (isStrictCollinearChain_iff a).mp ha
    have hsbtw_b {i j k : Fin n} (hij : i < j) (hjk : j < k) :
        (t i < t j ∧ t j < t k) ∨ (t k < t j ∧ t j < t i) := by
      have h := (f.sbtw_iff (a := ⟨a i, haX ⟨i, rfl⟩⟩) (b := ⟨a j, haX ⟨j, rfl⟩⟩)
        (c := ⟨a k, haX ⟨k, rfl⟩⟩)).mpr (by
          change Sbtw ℝ (a i) (a j) (a k); rw [ha_eq i, ha_eq j, ha_eq k]
          exact sbtw_of_strictMono_line hv₁ hta hij hjk)
      change Sbtw ℝ (b i) (b j) (b k) at h; rwa [ht_eq i, ht_eq j, ht_eq k, sbtw_line_iff hv] at h
    have ht_mid {j : Fin n} (hj0 : i0 < j) (hjN : j < iN) : 0 < t j ∧ t j < 1 := by
      rcases hsbtw_b hj0 hjN with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨ht0 ▸ h1, htN ▸ h2⟩
      · exfalso; linarith only [h1, h2, ht0, htN]
    refine ⟨p₀, v, t, hv, fun i j hij ↦ ?_, ht_eq⟩
    rcases (Fin.le_def.mpr (Nat.zero_le i.1) : i0 ≤ i).eq_or_lt with rfl | hi0
    · rcases (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.2) : j ≤ iN).eq_or_lt with rfl | hjN
      · rw [ht0, htN]; exact zero_lt_one
      · rw [ht0]; exact (ht_mid hij hjN).1
    · have hjle : j ≤ iN := Fin.le_def.mpr (Nat.le_sub_one_of_lt j.2)
      have hti := (ht_mid hi0 (hij.trans_le hjle)).1
      rcases hjle.eq_or_lt with rfl | hjN
      · rw [htN]; exact (ht_mid hi0 hij).2
      · rcases hsbtw_b hi0 hij with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h2; linarith only [hti, ht0, h2]]

lemma mem_convexHull_chain_iff_exists_wbtw {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} {a : Fin n → E} (ha : IsStrictCollinearChain a)
    {A : Set E} (hA : A ⊆ range a) {x : E} :
    x ∈ convexHull ℝ A ↔ ∃ u ∈ A, ∃ v ∈ A, Wbtw ℝ u x v := by
  classical
  refine ⟨fun hx ↦ ?_, fun ⟨u, huA, v, hvA, hwbtw⟩ ↦
    (convex_convexHull ℝ A).segment_subset (subset_convexHull ℝ A huA)
      (subset_convexHull ℝ A hvA) hwbtw.mem_segment⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp at hx
  obtain ⟨p₀, v, t, _, _, ha_eq⟩ := (isStrictCollinearChain_iff a).mp ha
  have hAfin : A.Finite := (Set.finite_range a).subset hA
  let S : Finset E := hAfin.toFinset
  let idx : E → ℝ := fun y ↦ if hy : y ∈ range a then t hy.choose else 0
  have hidx {y : E} (hy : y ∈ range a) : y = p₀ + idx y • v := by
    dsimp only [idx]; split_ifs; rw [← ha_eq]; exact hy.choose_spec.symm
  obtain ⟨u, huS, humin⟩ := S.exists_min_image idx (hAfin.toFinset_nonempty.mpr hAne)
  obtain ⟨w, hwS, hwmax⟩ := S.exists_max_image idx (hAfin.toFinset_nonempty.mpr hAne)
  have huA := hAfin.mem_toFinset.mp huS; have hwA := hAfin.mem_toFinset.mp hwS
  have hAseg : A ⊆ segment ℝ u w := fun y hy ↦ by
    have hyS := hAfin.mem_toFinset.mpr hy
    have hu_lt := humin y hyS; have hw_gt := hwmax y hyS
    rw [hidx (hA huA), hidx (hA hwA), hidx (hA hy)]
    rcases eq_or_ne (idx u) (idx w) with heq | hne
    · rw [le_antisymm (hw_gt.trans heq.symm.le) hu_lt, heq]; exact left_mem_segment ℝ _ _
    · have hden : 0 < idx w - idx u := sub_pos.mpr (lt_of_le_of_ne (humin w hwS) hne)
      refine ⟨(idx w - idx y) / (idx w - idx u), (idx y - idx u) / (idx w - idx u),
        div_nonneg (sub_nonneg.mpr hw_gt) hden.le, div_nonneg (sub_nonneg.mpr hu_lt) hden.le,
        by field_simp [hden.ne']; ring, ?_⟩
      rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul,
        show (idx w - idx y) / (idx w - idx u) + (idx y - idx u) / (idx w - idx u) = 1 by
          field_simp [hden.ne']; ring,
        show (idx w - idx y) / (idx w - idx u) * idx u +
            (idx y - idx u) / (idx w - idx u) * idx w = idx y by field_simp [hden.ne']; ring,
        one_smul]
  exact ⟨u, huA, w, hwA, mem_segment_iff_wbtw.mp (convexHull_min hAseg (convex_segment u w) hx)⟩

lemma wbtw_strictMono_line_iff {G : Type*} [AddCommGroup G] [Module ℝ G]
    [NoZeroSMulDivisors ℝ G] {n : ℕ} {p v : G} (hv : v ≠ 0) {t : Fin n → ℝ}
    (ht : StrictMono t) (i j k : Fin n) :
    Wbtw ℝ (p + t i • v) (p + t j • v) (p + t k • v) ↔
      (i ≤ j ∧ j ≤ k) ∨ (k ≤ j ∧ j ≤ i) := by
  constructor
  · intro hw
    by_cases hij : i = j
    · subst hij; exact (le_total i k).elim (fun h ↦ Or.inl ⟨le_rfl, h⟩) (fun h ↦ Or.inr ⟨h, le_rfl⟩)
    by_cases hjk : j = k
    · subst hjk; exact (le_total i j).elim (fun h ↦ Or.inl ⟨h, le_rfl⟩) (fun h ↦ Or.inr ⟨le_rfl, h⟩)
    have hs : Sbtw ℝ (p + t i • v) (p + t j • v) (p + t k • v) :=
      ⟨hw, fun h ↦ hij (ht.injective (line_coord_unique hv h)).symm,
        fun h ↦ hjk (ht.injective (line_coord_unique hv h))⟩
    rw [sbtw_line_iff hv, ht.lt_iff_lt, ht.lt_iff_lt, ht.lt_iff_lt, ht.lt_iff_lt] at hs
    exact hs.elim (fun h ↦ Or.inl ⟨h.1.le, h.2.le⟩) (fun h ↦ Or.inr ⟨h.1.le, h.2.le⟩)
  · rintro (⟨hij, hjk⟩ | ⟨hkj, hji⟩)
    · rcases hij.eq_or_lt with rfl | hij'
      · exact wbtw_self_left ℝ _ _
      · exact hjk.eq_or_lt.elim (fun h ↦ h ▸ wbtw_self_right ℝ _ _)
          (fun h ↦ (sbtw_of_strictMono_line hv ht hij' h).wbtw)
    · rcases hkj.eq_or_lt with rfl | hkj'
      · exact wbtw_self_right ℝ _ _
      · exact hji.eq_or_lt.elim (fun h ↦ h ▸ wbtw_self_left ℝ _ _)
          (fun h ↦ (sbtw_of_strictMono_line hv ht hkj' h).wbtw.symm)

private lemma configEquiv_of_strictCollinearChain {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NoZeroSMulDivisors ℝ E] [AddCommGroup F] [Module ℝ F] [NoZeroSMulDivisors ℝ F]
    {n : ℕ} {a : Fin n → E} {b : Fin n → F}
    (ha : IsStrictCollinearChain a) (hb : IsStrictCollinearChain b) :
    ConfigEquiv (range a) (range b) := by
  rw [configEquiv_def]
  let e : range a ≃ range b :=
    { toFun := fun x ↦ ⟨b x.2.choose, mem_range_self _⟩
      invFun := fun y ↦ ⟨a y.2.choose, mem_range_self _⟩
      left_inv := fun x ↦ Subtype.ext <| by
        change a (mem_range_self (α := F) (f := b) x.2.choose).choose = x.1
        rw [hb.injective (mem_range_self (α := F) (f := b) x.2.choose).choose_spec]
        exact x.2.choose_spec
      right_inv := fun y ↦ Subtype.ext <| by
        change b (mem_range_self (α := E) (f := a) y.2.choose).choose = y.1
        rw [ha.injective (mem_range_self (α := E) (f := a) y.2.choose).choose_spec]
        exact y.2.choose_spec }
  have he_apply (i : Fin n) : e ⟨a i, mem_range_self i⟩ = ⟨b i, mem_range_self i⟩ :=
    Subtype.ext (congrArg b (ha.injective (mem_range_self (α := E) (f := a) i).choose_spec))
  obtain ⟨p₁, v₁, ta, hv₁, hta, ha_eq⟩ := (isStrictCollinearChain_iff a).mp ha
  obtain ⟨p₂, v₂, tb, hv₂, htb, hb_eq⟩ := (isStrictCollinearChain_iff b).mp hb
  have hwbtw_iff {i j k : Fin n} : Wbtw ℝ (a i) (a j) (a k) ↔ Wbtw ℝ (b i) (b j) (b k) := by
    rw [ha_eq i, ha_eq j, ha_eq k, hb_eq i, hb_eq j, hb_eq k,
      wbtw_strictMono_line_iff hv₁ hta, wbtw_strictMono_line_iff hv₂ htb]
  have hw_img {u w z : range a} : Wbtw ℝ u.1 z.1 w.1 ↔ Wbtw ℝ (e u).1 (e z).1 (e w).1 := by
    obtain ⟨iu, hiu⟩ := u.2; obtain ⟨iw, hiw⟩ := w.2; obtain ⟨iz, hiz⟩ := z.2
    rw [show u = ⟨a iu, mem_range_self iu⟩ from Subtype.ext hiu.symm,
      show w = ⟨a iw, mem_range_self iw⟩ from Subtype.ext hiw.symm,
      show z = ⟨a iz, mem_range_self iz⟩ from Subtype.ext hiz.symm,
      he_apply, he_apply, he_apply]
    exact hwbtw_iff
  refine ⟨{ toEquiv := e, map_rchOperator' := fun A ↦ ?_ }⟩
  have hcompat (A : Set (range a)) (z : range a) :
      z ∈ rchOperator (range a) A ↔ e z ∈ rchOperator (range b) (e '' A) := by
    rw [mem_rchOperator_iff, mem_rchOperator_iff,
      mem_convexHull_chain_iff_exists_wbtw ha (Subtype.coe_image_subset (range a) A),
      mem_convexHull_chain_iff_exists_wbtw hb (Subtype.coe_image_subset (range b) (e '' A))]
    exact ⟨fun ⟨_, ⟨u, huA, rfl⟩, _, ⟨w, hwA, rfl⟩, hw⟩ ↦
        ⟨(e u).1, ⟨e u, ⟨u, huA, rfl⟩, rfl⟩, (e w).1, ⟨e w, ⟨w, hwA, rfl⟩, rfl⟩, hw_img.mp hw⟩,
      fun ⟨_, ⟨_, ⟨u, huA, rfl⟩, rfl⟩, _, ⟨_, ⟨w, hwA, rfl⟩, rfl⟩, hw⟩ ↦
        ⟨u.1, ⟨u, huA, rfl⟩, w.1, ⟨w, hwA, rfl⟩, hw_img.mpr hw⟩⟩
  ext y; obtain ⟨z, rfl⟩ := e.surjective y
  exact ⟨fun ⟨z', hz', heq⟩ ↦ (hcompat A z).mp (e.injective heq ▸ hz'),
    fun hy ↦ ⟨z, (hcompat A z).mpr hy, rfl⟩⟩

private lemma seg_inter_seg_singleton_of_perp {p q u₀ u₁ w₀ : EuclideanPlane} (hpq : p ≠ q)
    (hperp_u0 : perpLin (q - p) (u₀ - p) ≠ 0) (hw0_u : w₀ ∈ segment ℝ u₀ u₁)
    (hw0_p : w₀ ∈ segment ℝ p q) : segment ℝ u₀ u₁ ∩ segment ℝ p q = {w₀} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hw0_u, hw0_p⟩)
  intro w ⟨hwu, hwp⟩
  have hφ_seg {z : EuclideanPlane} (hz : z ∈ segment ℝ p q) : perpLin (q - p) (z - p) = 0 :=
    (mem_affineSpan_pair_iff_perpLin hpq).mp <|
      (affineSpan ℝ ({p, q} : Set EuclideanPlane)).convex.segment_subset
        (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp)) hz
  obtain ⟨t, _, rfl⟩ := (segment_eq_image ℝ u₀ u₁).subset hwu
  obtain ⟨t₀, _, ht₀⟩ := (segment_eq_image ℝ u₀ u₁).subset hw0_u
  dsimp only at ht₀
  have hφw := hφ_seg hwp; have hφ0 := hφ_seg hw0_p
  rw [linearMap_sub_lineMap] at hφw
  rw [← ht₀, linearMap_sub_lineMap] at hφ0
  have hdiff : perpLin (q - p) (u₁ - p) - perpLin (q - p) (u₀ - p) ≠ 0 := fun h ↦ hperp_u0 <| by
    rw [sub_eq_zero.mp h] at hφ0; linarith
  have ht_eq : t = t₀ := sub_eq_zero.mp <| (mul_eq_zero.mp (by linarith)).resolve_right hdiff
  change (1 - t) • u₀ + t • u₁ ∈ ({w₀} : Set EuclideanPlane); rw [ht_eq, ht₀, mem_singleton_iff]

private lemma not_mem_convexHull_of_lt {S : Set EuclideanPlane} {x₀ x : EuclideanPlane}
    (ℓ : EuclideanPlane →ₗ[ℝ] ℝ) (h0 : 0 < ℓ (x - x₀)) (hle : ∀ y ∈ S, ℓ (y - x₀) ≤ 0) :
    x ∉ convexHull ℝ S := fun hx ↦ by
  have hconv : Convex ℝ {y : EuclideanPlane | ℓ (y - x₀) ≤ 0} := fun a ha b hb u v hu hv huv ↦ by
    change ℓ (u • a + v • b - x₀) ≤ 0
    rw [show u • a + v • b - x₀ = u • (a - x₀) + v • (b - x₀) by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, huv, one_smul],
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu ha) (mul_nonpos_of_nonneg_of_nonpos hv hb)
  exact lt_irrefl (0 : ℝ) (lt_of_lt_of_le h0 (convexHull_min (fun y hy ↦ hle y hy) hconv hx))

private lemma not_mem_convexHull_of_opp_sign {S : Set EuclideanPlane} {x₀ x y : EuclideanPlane}
    (ℓ : EuclideanPlane →ₗ[ℝ] ℝ) (hxy : ℓ (x - x₀) * ℓ (y - x₀) < 0)
    (hS : ∀ u ∈ S, u = y ∨ ℓ (u - x₀) = 0) : x ∉ convexHull ℝ S := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt hxy)) with hx | hx
  · refine not_mem_convexHull_of_lt (-ℓ) (by simp only [LinearMap.neg_apply, neg_pos]; exact hx)
      fun u hu ↦ ?_
    rcases hS u hu with rfl | h0 <;> simp only [LinearMap.neg_apply, neg_nonpos]
    · nlinarith only [hxy, hx]
    · rw [h0]
  · refine not_mem_convexHull_of_lt ℓ hx fun u hu ↦ ?_
    rcases hS u hu with rfl | h0 <;> [nlinarith only [hxy, hx]; rw [h0]]

private lemma perpLin_mul_neg_of_mem_openSegment {a b m s s' : EuclideanPlane}
    (hm : m ∈ openSegment ℝ s s') (h0 : perpLin (b - a) (m - a) = 0)
    (hs : perpLin (b - a) (s - a) ≠ 0) :
    perpLin (b - a) (s - a) * perpLin (b - a) (s' - a) < 0 := by
  obtain ⟨t, ⟨ht0, ht1⟩, hts⟩ := (openSegment_eq_image ℝ s s').subset hm
  dsimp only at hts
  have hlin := linearMap_sub_lineMap (perpLin (b - a)) a s s' t
  rw [hts, h0] at hlin
  have heq : perpLin (b - a) (s' - a) = -((1 - t) / t) * perpLin (b - a) (s - a) := by
    field_simp [ht0.ne']; linarith
  rw [heq]; nlinarith [div_pos (sub_pos.mpr ht1) ht0, sq_pos_of_ne_zero hs]

end TransferHelpers

/-! ### Configuration-equivalence invariance (Section 4) -/

section Invariance

theorem ConfigEquiv.isLinearConfig {n : ℕ} {X Y : Set EuclideanPlane}
    (hXY : ConfigEquiv X Y) (hX : IsLinearConfig n X) : IsLinearConfig n Y := by
  rw [configEquiv_def] at hXY; obtain ⟨f⟩ := hXY
  rw [isLinearConfig_iff] at hX ⊢
  exact ⟨hX.1, have : Finite X := hX.2.1; Finite.of_equiv X f.toEquiv,
    (configEquiv_def.mpr ⟨f⟩).ncard_eq.symm.trans hX.2.2.1, f.collinear_iff_univ.mpr hX.2.2.2⟩

theorem ConfigEquiv.isTriangularConfig {n : ℕ} {X Y : Set EuclideanPlane}
    (hXY : ConfigEquiv X Y) (hX : IsTriangularConfig n X) : IsTriangularConfig n Y := by
  rw [configEquiv_def] at hXY; obtain ⟨f⟩ := hXY
  rw [isTriangularConfig_iff] at hX ⊢
  rcases hX with ⟨hn, a, s, ha, hncol, rfl⟩
  have haX : range a ⊆ insert s (range a) := subset_insert _ _
  let b : Fin n → EuclideanPlane := fun i ↦ (f ⟨a i, haX ⟨i, rfl⟩⟩).1
  let s' : EuclideanPlane := (f ⟨s, mem_insert _ _⟩).1
  have hY : insert s' (range b) = Y := by
    ext y; simp only [mem_insert_iff, mem_range]
    refine ⟨fun h ↦ by rcases h with rfl | ⟨i, rfl⟩ <;> exact (f _).2, fun hy ↦ ?_⟩
    obtain ⟨x, hx⟩ := EquivLike.surjective f ⟨y, hy⟩
    have hxy : (f x).1 = y := Subtype.ext_iff.mp hx
    rcases x.2 with hxs | ⟨i, hi⟩
    · exact Or.inl (hxy.symm.trans (congrArg (fun u : _ ↦ (f u).1) (Subtype.ext hxs)))
    · exact Or.inr ⟨i, (congrArg (fun u : _ ↦ (f u).1) (Subtype.ext hi)).trans hxy⟩
  refine ⟨hn, b, s', isStrictCollinearChain_of_configIso f ha haX, ?_, hY.symm⟩
  rw [hY]; exact f.collinear_iff_univ.not.mpr hncol

lemma configIso_isDiamondConfigWithCenter {p q : ℕ} {X Y : Set EuclideanPlane}
    {c : EuclideanPlane} (f : ConfigIso X Y) (hX : IsDiamondConfigWithCenter p q X c) :
    ∃ hc : c ∈ X, IsDiamondConfigWithCenter p q Y (f ⟨c, hc⟩).1 := by
  rw [isDiamondConfigWithCenter_iff] at hX
  rcases hX with ⟨hpq, z, s, s', hz, rfl, hs, hs', hinter, rfl⟩
  have hpq2 : 2 ≤ p + q := by
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or] at hpq; omega
  have hcX : z ⟨p, by omega⟩ ∈ insert s (insert s' (range z)) :=
    Or.inr (Or.inr ⟨⟨p, by omega⟩, rfl⟩)
  refine ⟨hcX, ?_⟩; rw [isDiamondConfigWithCenter_iff]
  have hzX : range z ⊆ insert s (insert s' (range z)) :=
    (subset_insert _ _).trans (subset_insert _ _)
  let z' : Fin (p + q + 1) → EuclideanPlane := fun i ↦ (f ⟨z i, hzX ⟨i, rfl⟩⟩).1
  let s₁ := (f ⟨s, mem_insert _ _⟩).1; let s₁' := (f ⟨s', Or.inr (mem_insert _ _)⟩).1
  have hz' := isStrictCollinearChain_of_configIso f hz hzX
  have hnc (a : EuclideanPlane) (ha : a ∈ insert s (insert s' (range z)))
      (hnca : ¬ Collinear ℝ (insert a (range z))) :
      ¬ Collinear ℝ (insert (f ⟨a, ha⟩).1 (range z')) := by
    have himg : Subtype.val '' (f '' (Subtype.val ⁻¹' insert a (range z))) =
        insert (f ⟨a, ha⟩).1 (range z') := by
      ext u; simp only [mem_image, mem_preimage, mem_insert_iff, mem_range]; constructor
      · rintro ⟨_, ⟨x, hxa | ⟨i, hi⟩, rfl⟩, rfl⟩
        · exact Or.inl (congrArg (fun u : _ ↦ (f u).1) (Subtype.ext hxa))
        · exact Or.inr ⟨i, congrArg (fun u : _ ↦ (f u).1) (Subtype.ext hi)⟩
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨f ⟨a, ha⟩, ⟨⟨a, ha⟩, Or.inl rfl, rfl⟩, rfl⟩
        · exact ⟨f ⟨z i, hzX ⟨i, rfl⟩⟩, ⟨⟨z i, hzX ⟨i, rfl⟩⟩, Or.inr ⟨i, rfl⟩, rfl⟩, rfl⟩
    have hsub : insert a (range z) ⊆ insert s (insert s' (range z)) := by
      rintro u (rfl | hu); exacts [ha, hzX hu]
    have hcol' := (f.collinear_iff (Subtype.val ⁻¹' insert a (range z))).not.mpr
      (by rwa [image_val_preimage_sub hsub])
    rwa [himg] at hcol'
  have hs₁_nc := hnc s (mem_insert _ _) hs
  refine ⟨hpq, z', s₁, s₁', hz', rfl, hs₁_nc, hnc s' (Or.inr (mem_insert _ _)) hs', ?_, ?_⟩
  · have hz'0N : z' ⟨0, by omega⟩ ≠ z' ⟨p + q, by omega⟩ :=
      fun heq ↦ absurd (hz'.injective heq) (by simp; omega)
    refine seg_inter_seg_singleton_of_perp hz'0N
      (fun h0 ↦ hs₁_nc <| notMem_affineSpan_pair_of_not_collinear hz'.collinear_range
        ⟨⟨0, by omega⟩, rfl⟩ ⟨⟨p + q, by omega⟩, rfl⟩ hz'0N hs₁_nc |>.elim <|
          (mem_affineSpan_pair_iff_perpLin hz'0N).mpr h0)
      (mem_segment_iff_wbtw.mpr <| (f.wbtw_iff (a := ⟨s, mem_insert _ _⟩)
        (b := ⟨z ⟨p, by omega⟩, hcX⟩) (c := ⟨s', Or.inr (mem_insert _ _)⟩)).mpr
        (mem_segment_iff_wbtw.mp (hinter.symm ▸ mem_singleton _).1))
      (mem_segment_iff_wbtw.mpr <| (f.wbtw_iff (a := ⟨z ⟨0, by omega⟩, hzX ⟨_, rfl⟩⟩)
        (b := ⟨z ⟨p, by omega⟩, hcX⟩) (c := ⟨z ⟨p + q, by omega⟩, hzX ⟨_, rfl⟩⟩)).mpr
        (mem_segment_iff_wbtw.mp (hinter.symm ▸ mem_singleton _).2))
  · ext y; simp only [mem_insert_iff, mem_range]
    refine ⟨fun hy ↦ ?_, fun h ↦ by rcases h with rfl | rfl | ⟨i, rfl⟩ <;> exact (f _).2⟩
    obtain ⟨x, hx⟩ := EquivLike.surjective f ⟨y, hy⟩
    have hxy : (f x).1 = y := Subtype.ext_iff.mp hx
    rcases x.2 with hxs | hxs' | ⟨i, hi⟩
    · exact Or.inl (hxy.symm.trans (congrArg (fun u : _ ↦ (f u).1) (Subtype.ext hxs)))
    · exact Or.inr (Or.inl (hxy.symm.trans (congrArg (fun u : _ ↦ (f u).1) (Subtype.ext hxs'))))
    · exact Or.inr (Or.inr ⟨i, (congrArg (fun u : _ ↦ (f u).1) (Subtype.ext hi)).trans hxy⟩)

theorem ConfigEquiv.isDiamondConfig {p q : ℕ} {X Y : Set EuclideanPlane}
    (hXY : ConfigEquiv X Y) (hX : IsDiamondConfig p q X) : IsDiamondConfig p q Y := by
  rw [configEquiv_def] at hXY; obtain ⟨f⟩ := hXY
  rw [isDiamondConfig_iff] at hX ⊢; obtain ⟨c, hc⟩ := hX
  obtain ⟨hcX, hY⟩ := configIso_isDiamondConfigWithCenter f hc
  exact ⟨(f ⟨c, hcX⟩).1, hY⟩

private lemma not_two_neg_inConvexPosition {S : Set EuclideanPlane} (hconv : InConvexPosition S)
    {p q r d : EuclideanPlane} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hd : d ∈ S)
    (hpq : p ≠ q) (hpr : p ≠ r) (hpd : p ≠ d)
    {c₁ c₂ c₃ : ℝ} (hc1 : 0 < c₁) (hc2 : c₂ < 0) (hc3 : c₃ < 0)
    (hcsum : c₁ + c₂ + c₃ = 1) (hcomb : d = c₁ • p + c₂ • q + c₃ • r) : False := by
  have hp_eq : p = (1 / c₁) • d + (-c₂ / c₁) • q + (-c₃ / c₁) • r := by
    rw [hcomb]; refine PiLp.ext fun k ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hc1.ne']; ring
  have hden : 0 < -c₂ / c₁ + -c₃ / c₁ :=
    add_pos (div_pos (neg_pos.mpr hc2) hc1) (div_pos (neg_pos.mpr hc3) hc1)
  have hconv_set := convex_convexHull ℝ (S \ {p})
  have hqr_mem : ((-c₂ / c₁) / (-c₂ / c₁ + -c₃ / c₁)) • q +
      ((-c₃ / c₁) / (-c₂ / c₁ + -c₃ / c₁)) • r ∈ convexHull ℝ (S \ {p}) :=
    hconv_set.segment_subset (subset_convexHull ℝ _ ⟨hq, hpq.symm⟩)
      (subset_convexHull ℝ _ ⟨hr, hpr.symm⟩)
      ⟨(-c₂ / c₁) / (-c₂ / c₁ + -c₃ / c₁), (-c₃ / c₁) / (-c₂ / c₁ + -c₃ / c₁),
        div_nonneg (div_nonneg (neg_pos.mpr hc2).le hc1.le) hden.le,
        div_nonneg (div_nonneg (neg_pos.mpr hc3).le hc1.le) hden.le,
        by rw [← add_div, div_self hden.ne'], rfl⟩
  have hmem : p ∈ convexHull ℝ (S \ {p}) := by
    have hmem' := hconv_set.segment_subset (subset_convexHull ℝ _ ⟨hd, hpd.symm⟩) hqr_mem
      ⟨1 / c₁, -c₂ / c₁ + -c₃ / c₁, div_nonneg zero_le_one hc1.le, hden.le,
        by field_simp [hc1.ne']; linarith, rfl⟩
    rwa [← show p = (1 / c₁) • d + (-c₂ / c₁ + -c₃ / c₁) •
        (((-c₂ / c₁) / (-c₂ / c₁ + -c₃ / c₁)) • q +
          ((-c₃ / c₁) / (-c₂ / c₁ + -c₃ / c₁)) • r) by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hden.ne',
        mul_div_cancel₀ _ hden.ne', ← add_assoc, ← hp_eq]] at hmem'
  exact (inConvexPosition_iff.mp hconv) p hp hmem

private lemma seg_inter_of_opp_bary {u₀ v₁ v₂ d : EuclideanPlane} {c₁ c₂ c₃ : ℝ}
    (hc1 : c₁ < 0) (hc2 : 0 < c₂) (hc3 : 0 < c₃) (hsum : c₁ + c₂ + c₃ = 1)
    (hcomb : d = c₁ • u₀ + c₂ • v₁ + c₃ • v₂) :
    ∃ m, m ∈ segment ℝ v₁ v₂ ∩ segment ℝ u₀ d := by
  have hden1 : 0 < 1 - c₁ := by linarith
  have hden2 : 0 < c₂ + c₃ := by linarith
  have hden_eq : 1 - c₁ = c₂ + c₃ := by linarith
  refine ⟨(c₂ / (c₂ + c₃)) • v₁ + (c₃ / (c₂ + c₃)) • v₂,
    ⟨c₂ / (c₂ + c₃), c₃ / (c₂ + c₃), div_nonneg hc2.le hden2.le,
      div_nonneg hc3.le hden2.le, by field_simp [hden2.ne'], rfl⟩,
    ⟨-c₁ / (1 - c₁), 1 / (1 - c₁), div_nonneg (by linarith) hden1.le,
      div_nonneg zero_le_one hden1.le, by field_simp [hden1.ne']; ring, ?_⟩⟩
  rw [hcomb, ← hden_eq]; refine PiLp.ext fun k ↦ ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hden1.ne']; ring

private lemma isSubdiamond_one_one_of_diag_inter {Y : Set EuclideanPlane}
    (u₀ u₂ v₁ v₂ : EuclideanPlane) (hpair : Y = {u₀, u₂, v₁, v₂}) (hu02 : u₀ ≠ u₂)
    (hnc1 : ¬ Collinear ℝ ({v₁, u₀, u₂} : Set EuclideanPlane))
    (hnc2 : ¬ Collinear ℝ ({v₂, u₀, u₂} : Set EuclideanPlane))
    (hnc3 : ¬ Collinear ℝ ({u₀, v₁, v₂} : Set EuclideanPlane))
    (hnc4 : ¬ Collinear ℝ ({u₂, v₁, v₂} : Set EuclideanPlane))
    (hm : ∃ m, m ∈ segment ℝ v₁ v₂ ∩ segment ℝ u₀ u₂) : IsSubdiamondConfig 1 1 Y := by
  obtain ⟨m, hm1, hm2⟩ := hm
  have hm_ne {x y z : EuclideanPlane} (hnc : ¬ Collinear ℝ ({x, y, z} : Set EuclideanPlane))
      (hseg : m ∈ segment ℝ y z) : m ≠ x := fun h ↦
    hnc ((mem_segment_iff_wbtw.mp (h ▸ hseg)).collinear.subset
      (by rintro w (rfl | rfl | rfl) <;> simp))
  have hsbtw : Sbtw ℝ u₀ m u₂ := ⟨mem_segment_iff_wbtw.mp hm2, hm_ne hnc3 hm1, hm_ne hnc4 hm1⟩
  have hz : IsStrictCollinearChain ![u₀, m, u₂] := by
    rw [isStrictCollinearChain_iff]
    obtain ⟨⟨r, ⟨hr0, hr1⟩, hrm⟩, _⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp hsbtw
    refine ⟨u₀, u₂ - u₀, ![0, r, 1], sub_ne_zero.mpr hu02.symm,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith, fun i ↦ ?_⟩
    fin_cases i <;> [simp;
      (simp [← hrm, AffineMap.lineMap_apply_module, sub_smul, one_smul, smul_sub]; abel); simp]
  have hrange : range ![u₀, m, u₂] = {u₀, m, u₂} := by
    ext x; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
      fun h ↦ by rcases h with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]⟩
  have hinter_eq : segment ℝ v₁ v₂ ∩ segment ℝ u₀ u₂ = {m} :=
    seg_inter_seg_singleton_of_perp hu02
      (fun h0 ↦ hnc1 ((collinear_insert_pair_iff hu02).mpr h0 |>.subset
        (by rintro z (rfl | rfl | rfl) <;> simp))) hm1 hm2
  have hD : IsDiamondConfigWithCenter 1 1 (insert v₁ (insert v₂ (range ![u₀, m, u₂]))) m := by
    rw [isDiamondConfigWithCenter_iff]
    refine ⟨by simp, ![u₀, m, u₂], v₁, v₂, hz, rfl, ?_, ?_, hinter_eq, rfl⟩
    · rw [hrange]; exact fun h ↦ hnc1 (h.subset (by rintro u (rfl | rfl | rfl) <;> simp))
    · rw [hrange]; exact fun h ↦ hnc2 (h.subset (by rintro u (rfl | rfl | rfl) <;> simp))
  have hm_not : m ∉ Y := by
    intro hmY; rw [hpair] at hmY
    rcases hmY with rfl | rfl | rfl | rfl
    · exact hm_ne hnc3 hm1 rfl
    · exact hm_ne hnc4 hm1 rfl
    · exact hm_ne hnc1 hm2 rfl
    · exact hm_ne hnc2 hm2 rfl
  rw [isSubdiamondConfig_iff]
  refine ⟨insert v₁ (insert v₂ (range ![u₀, m, u₂])), m, hD, ?_⟩
  rw [hrange, hpair]; ext z; simp only [mem_insert_iff, mem_singleton_iff, mem_sdiff]
  exact ⟨fun h ↦ ⟨by rcases h with rfl | rfl | rfl | rfl <;> tauto,
      fun hz' ↦ hm_not (hpair ▸ by simp [hz' ▸ h])⟩,
    fun ⟨h1, _⟩ ↦ by rcases h1 with rfl | rfl | rfl | rfl | rfl <;> tauto⟩

private lemma inConvexPosition_four_isSubdiamond_one_one {Y : Set EuclideanPlane}
    (hcard : Y.ncard = 4) (hconv : InConvexPosition Y) : IsSubdiamondConfig 1 1 Y := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := ncard_eq_four.mp hcard
  have hgen := hconv.inGeneralPosition; rw [inGeneralPosition_iff_forall_triple] at hgen
  have hnc_abc := hgen (by simp) (by simp) (by simp) hab hbc hac
  let Δ := (c 0 - b 0) * (a 1 - b 1) - (c 1 - b 1) * (a 0 - b 0)
  have hΔ : perpLin (c - b) (a - b) ≠ 0 := fun h0 ↦ hnc_abc
    ((collinear_insert_pair_iff hbc).mpr h0 |>.subset (by rintro z (rfl | rfl | rfl) <;> simp))
  have hΔ' : Δ ≠ 0 := by simpa [Δ, perpLin_apply] using hΔ
  let φ₁ := perpLin (c - b) (d - b) / Δ; let φ₂ := perpLin (a - c) (d - c) / Δ
  let φ₃ := perpLin (b - a) (d - a) / Δ
  have hsum : φ₁ + φ₂ + φ₃ = 1 := by
    simp only [φ₁, φ₂, φ₃, perpLin_apply, PiLp.sub_apply]; field_simp [hΔ']; dsimp only [Δ]; ring
  have hcomb : d = φ₁ • a + φ₂ • b + φ₃ • c := PiLp.ext fun k ↦ by
    fin_cases k <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, φ₁, φ₂, φ₃,
      perpLin_apply, PiLp.sub_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      field_simp [hΔ'] <;> dsimp only [Δ] <;> ring
  have hnz1 : φ₁ ≠ 0 := fun h0 ↦ hgen (by simp) (by simp) (by simp) hbc hcd hbd <|
    (collinear_insert_pair_iff hbc).mpr ((div_eq_zero_iff.mp h0).resolve_right hΔ')
  have hnz2 : φ₂ ≠ 0 := fun h0 ↦ hgen (by simp) (by simp) (by simp) hac hcd had <|
    ((collinear_insert_pair_iff hac.symm).mpr ((div_eq_zero_iff.mp h0).resolve_right hΔ')).subset
      (by rintro z (rfl | rfl | rfl) <;> simp)
  have hnz3 : φ₃ ≠ 0 := fun h0 ↦ hgen (by simp) (by simp) (by simp) hab hbd had <|
    ((collinear_insert_pair_iff hab).mpr ((div_eq_zero_iff.mp h0).resolve_right hΔ')).subset
      (by rintro z (rfl | rfl | rfl) <;> simp)
  have hnot_all_pos : ¬ (0 < φ₁ ∧ 0 < φ₂ ∧ 0 < φ₃) := by
    rintro ⟨h1, h2, h3⟩
    have hbc_pos : 0 < φ₂ + φ₃ := add_pos h2 h3
    have hbc_mem : (φ₂ / (φ₂ + φ₃)) • b + (φ₃ / (φ₂ + φ₃)) • c ∈
        convexHull ℝ ({a, b, c} : Set EuclideanPlane) :=
      (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) ⟨φ₂ / (φ₂ + φ₃), φ₃ / (φ₂ + φ₃),
          div_nonneg h2.le hbc_pos.le, div_nonneg h3.le hbc_pos.le,
          by field_simp [hbc_pos.ne'], rfl⟩
    have hmem : d ∈ convexHull ℝ ({a, b, c} : Set EuclideanPlane) := by
      rw [hcomb, show φ₁ • a + φ₂ • b + φ₃ • c = φ₁ • a + (φ₂ + φ₃) •
          ((φ₂ / (φ₂ + φ₃)) • b + (φ₃ / (φ₂ + φ₃)) • c) by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc_pos.ne',
          mul_div_cancel₀ _ hbc_pos.ne', add_assoc]]
      exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp)) hbc_mem
        ⟨φ₁, φ₂ + φ₃, h1.le, hbc_pos.le, by linarith, rfl⟩
    refine (inConvexPosition_iff.mp hconv) d (by simp) (convexHull_mono ?_ hmem)
    rintro z (rfl | rfl | rfl); exacts [⟨by simp, had⟩, ⟨by simp, hbd⟩, ⟨by simp, hcd⟩]
  have hdiag (u₀ v₁ v₂ : EuclideanPlane)
      (hset : ({a, b, c, d} : Set EuclideanPlane) = {u₀, d, v₁, v₂})
      (hud : u₀ ≠ d) (huv1 : u₀ ≠ v₁) (huv2 : u₀ ≠ v₂) (hdv1 : d ≠ v₁) (hdv2 : d ≠ v₂)
      (hv12 : v₁ ≠ v₂) (hu₀ : u₀ ∈ ({a, b, c, d} : Set EuclideanPlane))
      (hv₁ : v₁ ∈ ({a, b, c, d} : Set EuclideanPlane))
      (hv₂ : v₂ ∈ ({a, b, c, d} : Set EuclideanPlane)) {k₁ k₂ k₃ : ℝ}
      (hk1 : k₁ < 0) (hk2 : 0 < k₂) (hk3 : 0 < k₃) (hksum : k₁ + k₂ + k₃ = 1)
      (hkcomb : d = k₁ • u₀ + k₂ • v₁ + k₃ • v₂) : IsSubdiamondConfig 1 1 {a, b, c, d} :=
    isSubdiamond_one_one_of_diag_inter u₀ d v₁ v₂ hset hud
      (hgen hv₁ hu₀ (by simp) huv1.symm hud hdv1.symm)
      (hgen hv₂ hu₀ (by simp) huv2.symm hud hdv2.symm)
      (hgen hu₀ hv₁ hv₂ huv1 hv12 huv2)
      (hgen (by simp) hv₁ hv₂ hdv1 hv12 hdv2)
      (seg_inter_of_opp_bary hk1 hk2 hk3 hksum hkcomb)
  rcases lt_or_gt_of_ne hnz1 with h1 | h1 <;> rcases lt_or_gt_of_ne hnz2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne hnz3 with h3 | h3
  · exfalso; linarith only [hsum, h1, h2, h3]
  · exact absurd (not_two_neg_inConvexPosition hconv (by simp) (by simp) (by simp) (by simp)
      hac.symm hbc.symm hcd h3 h1 h2 (by linarith) (hcomb.trans (by abel))) False.elim
  · exact absurd (not_two_neg_inConvexPosition hconv (by simp) (by simp) (by simp) (by simp)
      hab.symm hbc hbd h2 h1 h3 (by linarith) (hcomb.trans (by abel))) False.elim
  · exact hdiag a b c (by ext; simp; tauto) had hab hac hbd.symm hcd.symm hbc
      (by simp) (by simp) (by simp) h1 h2 h3 hsum hcomb
  · exact absurd (not_two_neg_inConvexPosition hconv (by simp) (by simp) (by simp) (by simp)
      hab hac had h1 h2 h3 hsum hcomb) False.elim
  · exact hdiag b a c (by ext; simp; tauto) hbd hab.symm hbc had.symm hcd.symm hac
      (by simp) (by simp) (by simp) h2 h1 h3 (by linarith) (hcomb.trans (by abel))
  · exact hdiag c a b (by ext; simp; tauto) hcd hac.symm hbc.symm had.symm hbd.symm hab
      (by simp) (by simp) (by simp) h3 h1 h2 (by linarith) (hcomb.trans (by abel))
  · exact absurd ⟨h1, h2, h3⟩ hnot_all_pos

private lemma isSubdiamond_one_one_inConvexPosition {X : Set EuclideanPlane}
    (hX : IsSubdiamondConfig 1 1 X) : InConvexPosition X := by
  rw [isSubdiamondConfig_iff] at hX; rcases hX with ⟨D, c, hD, rfl⟩
  rw [isDiamondConfigWithCenter_iff] at hD
  rcases hD with ⟨_, z, s, s', hz, rfl, hs, hs', hinter, rfl⟩
  have h02 : z 0 ≠ z 2 := fun h ↦ absurd (hz.injective h) (by decide)
  have h01 : z 0 ≠ z 1 := fun h ↦ absurd (hz.injective h) (by decide)
  have h1s : z 1 ≠ s := fun h ↦
    hs (hz.collinear_range.subset (by rintro u (rfl | hu) <;> [exact h ▸ ⟨1, rfl⟩; exact hu]))
  have h1s' : z 1 ≠ s' := fun h ↦
    hs' (hz.collinear_range.subset (by rintro u (rfl | hu) <;> [exact h ▸ ⟨1, rfl⟩; exact hu]))
  have hss' : s ≠ s' := by
    rintro rfl; have h := (hinter.symm ▸ mem_singleton (z 1)).1; rw [segment_same] at h
    exact h1s h
  have hseg_s : z 1 ∈ openSegment ℝ s s' := openSegment_eq_image_lineMap ℝ s s' ▸
    Sbtw.mem_image_Ioo ⟨mem_segment_iff_wbtw.mp (hinter.symm ▸ mem_singleton _).1, h1s, h1s'⟩
  have hseg_z : z 1 ∈ openSegment ℝ (z 0) (z 2) := by
    obtain ⟨p₀, v, t, hv, ht, hz_eq⟩ := (isStrictCollinearChain_iff z).mp hz
    rw [openSegment_eq_image_lineMap, hz_eq 0, hz_eq 1, hz_eq 2]
    exact Sbtw.mem_image_Ioo (sbtw_of_strictMono_line hv ht (by decide) (by decide))
  have hax0 (i : Fin 3) : perpLin (z 2 - z 0) (z i - z 0) = 0 :=
    (collinear_insert_pair_iff h02).mp (hz.collinear_range.subset
      (by rintro u (rfl | rfl | rfl) <;> exact mem_range_self _))
  have hopp_ax : perpLin (z 2 - z 0) (s - z 0) * perpLin (z 2 - z 0) (s' - z 0) < 0 :=
    perpLin_mul_neg_of_mem_openSegment hseg_s (hax0 1) fun h0' ↦ hs <|
      (collinear_affineSpan_pair (z 0) (z 2)).subset fun u hu ↦ by
        rcases hu with rfl | hu
        · exact (mem_affineSpan_pair_iff_perpLin h02).mpr h0'
        · exact (hz.collinear_range.affineSpan_eq_of_ne ⟨0, rfl⟩ ⟨2, rfl⟩ h02).symm ▸
            subset_affineSpan ℝ _ hu
  have hopp_st : perpLin (s' - s) (z 0 - s) * perpLin (s' - s) (z 2 - s) < 0 :=
    perpLin_mul_neg_of_mem_openSegment hseg_z
      ((collinear_insert_pair_iff hss').mp ((mem_segment_iff_wbtw.mp
        (openSegment_subset_segment ℝ s s' hseg_s)).collinear.subset (by
          rintro u (rfl | rfl | rfl) <;> simp)))
      fun h0' ↦ hs <| (collinear_affineSpan_pair s s').subset fun u hu ↦ by
        have hle : affineSpan ℝ ({z 0, z 1} : Set EuclideanPlane) ≤
            affineSpan ℝ ({s, s'} : Set EuclideanPlane) := affineSpan_le.mpr <| by
          rintro w (rfl | rfl)
          · exact (mem_affineSpan_pair_iff_perpLin hss').mpr h0'
          · exact (affineSpan ℝ ({s, s'} : Set EuclideanPlane)).convex.segment_subset
              (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
              (openSegment_subset_segment ℝ s s' hseg_s)
        rcases hu with rfl | hu
        · exact subset_affineSpan ℝ _ (by simp)
        · exact hle ((hz.collinear_range.affineSpan_eq_of_ne ⟨0, rfl⟩ ⟨1, rfl⟩ h01).symm ▸
            subset_affineSpan ℝ _ hu)
  rw [inConvexPosition_iff]
  rintro x ⟨rfl | rfl | ⟨i, rfl⟩, hx1⟩
  · refine not_mem_convexHull_of_opp_sign (perpLin (z 2 - z 0)) hopp_ax fun u ⟨⟨hu, _⟩, hus⟩ ↦ ?_
    rcases hu with rfl | rfl | ⟨i, rfl⟩; exacts [absurd rfl hus, Or.inl rfl, Or.inr (hax0 i)]
  · refine not_mem_convexHull_of_opp_sign (perpLin (z 2 - z 0))
      (mul_comm (perpLin (z 2 - z 0) (s - z 0)) _ ▸ hopp_ax) fun u ⟨⟨hu, _⟩, hus'⟩ ↦ ?_
    rcases hu with rfl | rfl | ⟨i, rfl⟩; exacts [Or.inl rfl, absurd rfl hus', Or.inr (hax0 i)]
  · fin_cases i
    · refine not_mem_convexHull_of_opp_sign (perpLin (s' - s)) hopp_st fun u ⟨⟨hu, hu1⟩, hu0⟩ ↦ ?_
      rcases hu with rfl | rfl | ⟨j, rfl⟩
      · exact Or.inr (by simp)
      · exact Or.inr (perpLin_self _)
      · fin_cases j <;> [exact absurd rfl hu0; exact absurd rfl hu1; exact Or.inl rfl]
    · exact absurd rfl hx1
    · refine not_mem_convexHull_of_opp_sign (perpLin (s' - s))
        (mul_comm (perpLin (s' - s) (z 0 - s)) _ ▸ hopp_st) fun u ⟨⟨hu, hu1⟩, hu2⟩ ↦ ?_
      rcases hu with rfl | rfl | ⟨j, rfl⟩
      · exact Or.inr (by simp)
      · exact Or.inr (perpLin_self _)
      · fin_cases j <;> [exact Or.inl rfl; exact absurd rfl hu1; exact absurd rfl hu2]

private lemma configIso_isSubdiamond_ge_two {p q : ℕ} {X Y : Set EuclideanPlane}
    (hq2 : 2 ≤ q) (f : ConfigIso X Y) (hX : IsSubdiamondConfig p q X) :
    IsSubdiamondConfig p q Y := by
  rw [isSubdiamondConfig_iff] at hX; rcases hX with ⟨D, c, hD, rfl⟩
  rw [isDiamondConfigWithCenter_iff] at hD
  rcases hD with ⟨hpq, z, s, s', hz, rfl, hs, hs', hinter, rfl⟩
  let j0 : Fin (p + q + 1) := ⟨0, by omega⟩; let j_p : Fin (p + q + 1) := ⟨p, by omega⟩
  let j_p1 : Fin (p + q + 1) := ⟨p + 1, by omega⟩; let j_N : Fin (p + q + 1) := ⟨p + q, by omega⟩
  have hjp1_ne : j_p1.1 ≠ p := by dsimp [j_p1]; omega
  have hjN_ne : j_N.1 ≠ p := by dsimp [j_N]; omega
  have hjp1 : j_p < j_p1 := Fin.mk_lt_mk.mpr (by omega)
  have hjp1N : j_p1 < j_N := Fin.mk_lt_mk.mpr (by omega)
  let c := z j_p; let a₁ := z j_p1; let a₂ := z j_N
  have hzX {i : Fin (p + q + 1)} (hi : i.1 ≠ p) : z i ∈ insert s (insert s' (range z)) \ {c} :=
    ⟨Or.inr (Or.inr ⟨i, rfl⟩), fun h ↦ hi (Fin.mk.inj (hz.injective h))⟩
  have hstar_not {u} (hnc : ¬ Collinear ℝ (insert u (range z))) : u ∉ range z := fun hm ↦
    hnc (hz.collinear_range.subset (by rintro w (rfl | hw) <;> assumption))
  have hs_not := hstar_not hs
  have hsX : s ∈ insert s (insert s' (range z)) \ {c} :=
    ⟨mem_insert _ _, fun h ↦ hs_not (h ▸ mem_range_self _)⟩
  have hs'X : s' ∈ insert s (insert s' (range z)) \ {c} :=
    ⟨Or.inr (mem_insert _ _), fun h ↦ hstar_not hs' (h ▸ mem_range_self _)⟩
  have ha₁X := hzX hjp1_ne; have ha₂X := hzX hjN_ne
  let s₁ := (f ⟨s, hsX⟩).1; let s₁' := (f ⟨s', hs'X⟩).1
  let b₁ := (f ⟨a₁, ha₁X⟩).1; let b₂ := (f ⟨a₂, ha₂X⟩).1
  have hss' : s ≠ s' := by
    rintro rfl; have h := (hinter.symm ▸ mem_singleton c).1; rw [segment_same] at h
    exact hs_not (h ▸ mem_range_self _)
  have hca₂ : c ≠ a₂ := fun h ↦ absurd (Fin.mk.inj (hz.injective h)) (by omega)
  have ha₁₂ : a₁ ≠ a₂ := fun h ↦ absurd (Fin.mk.inj (hz.injective h)) (by omega)
  have hnc_ssa₂ : ¬ Collinear ℝ ({s, s', a₂} : Set EuclideanPlane) := fun hcol ↦ by
    have hsp := (hcol.affineSpan_eq_of_ne (by simp) (by simp) hss').symm
    have hcol2 : Collinear ℝ ({s, c, a₂} : Set EuclideanPlane) :=
      (collinear_affineSpan_pair s s').subset fun u hu ↦ by
        rcases hu with rfl | rfl | rfl
        · exact subset_affineSpan ℝ _ (by simp)
        · exact (affineSpan ℝ ({s, s'} : Set EuclideanPlane)).convex.segment_subset
            (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
            (hinter.symm ▸ mem_singleton c).1
        · exact hsp ▸ subset_affineSpan ℝ _ (by simp)
    exact notMem_affineSpan_pair_of_not_collinear hz.collinear_range ⟨j_p, rfl⟩ ⟨j_N, rfl⟩ hca₂ hs
      (hcol2.mem_affineSpan_of_mem_of_ne (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        (Or.inl rfl) hca₂)
  have hnc_ssb : ¬ Collinear ℝ ({s₁, s₁', b₂} : Set EuclideanPlane) :=
    (configIso_collinear_triple f).not.mpr hnc_ssa₂
  have hb₁_hull : b₁ ∈ convexHull ℝ ({s₁, s₁', b₂} : Set EuclideanPlane) := by
    obtain ⟨p₀, v, tf, hv, htf, hz_eq⟩ := (isStrictCollinearChain_iff z).mp hz
    have hc_hull : c ∈ convexHull ℝ ({s, s', a₂} : Set EuclideanPlane) :=
      (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (hinter.symm ▸ mem_singleton c).1
    have ha₁_hull : a₁ ∈ convexHull ℝ ({s, s', a₂} : Set EuclideanPlane) :=
      (convex_convexHull ℝ _).segment_subset hc_hull (y := a₂) (subset_convexHull ℝ _ (by simp))
        (by dsimp only [c, a₁, a₂]; rw [hz_eq j_p, hz_eq j_p1, hz_eq j_N]
            exact (sbtw_of_strictMono_line hv htf hjp1 hjp1N).wbtw.mem_segment)
    have hmemY : f ⟨a₁, ha₁X⟩ ∈ rchOperator Y (f '' {⟨s, hsX⟩, ⟨s', hs'X⟩, ⟨a₂, ha₂X⟩}) := by
      rw [← f.map_rchOperator]; refine ⟨⟨a₁, ha₁X⟩, ?_, rfl⟩
      rw [mem_rchOperator_iff, image_insert_eq, image_pair]; exact ha₁_hull
    rwa [mem_rchOperator_iff, image_insert_eq, image_insert_eq, image_pair, image_pair] at hmemY
  obtain h_eq | ⟨y, hy, hby⟩ := TauCeti.mem_convexHull_insert.mp hb₁_hull
  · exact absurd (Subtype.mk.inj (EquivLike.injective f (Subtype.ext h_eq)))
      (fun h ↦ hs_not (h ▸ mem_range_self _))
  rw [convexHull_pair] at hy; rw [segment_eq_image] at hy hby
  obtain ⟨v, ⟨hv0, hv1⟩, rfl⟩ := hy; obtain ⟨u, ⟨hu0, hu1⟩, hbu⟩ := hby; dsimp only at hbu
  let α := 1 - u; let β := u * (1 - v); let γ := u * v
  have hcomb : b₁ = α • s₁ + β • s₁' + γ • b₂ := by
    rw [← hbu, smul_add, smul_smul, smul_smul, add_assoc]
  have hu_pos : 0 < u := hu0.lt_of_ne' fun h0 ↦ by
    rw [h0, sub_zero, one_smul, zero_smul, add_zero] at hbu
    exact hs_not (Subtype.mk.inj (EquivLike.injective f (Subtype.ext hbu.symm)) ▸ mem_range_self _)
  have hnot_star_wbtw {u₀ : EuclideanPlane} (huX : u₀ ∈ insert s (insert s' (range z)) \ {c})
      (hncu : ¬ Collinear ℝ (insert u₀ (range z))) : ¬ Wbtw ℝ (f ⟨u₀, huX⟩).1 b₁ b₂ := fun hw ↦ by
    rw [f.wbtw_iff (a := ⟨u₀, huX⟩) (b := ⟨a₁, ha₁X⟩) (c := ⟨a₂, ha₂X⟩)] at hw
    exact notMem_affineSpan_pair_of_not_collinear hz.collinear_range ⟨j_p1, rfl⟩ ⟨j_N, rfl⟩
      ha₁₂ hncu (hw.collinear.mem_affineSpan_of_mem_of_ne (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr rfl)) (Or.inl rfl) ha₁₂)
  have hu_lt : u < 1 := hu1.lt_of_ne fun h1 ↦ hnot_star_wbtw hs'X hs' <| by
    rw [h1, sub_self, zero_smul, one_smul, zero_add] at hbu
    exact mem_segment_iff_wbtw.mp ⟨1 - v, v, sub_nonneg.mpr hv1, hv0, sub_add_cancel 1 v, hbu⟩
  have hv_pos : 0 < v := hv0.lt_of_ne' fun h0 ↦ by
    rw [h0, sub_zero, one_smul, zero_smul, add_zero] at hbu
    have hw := (f.wbtw_iff (a := ⟨s, hsX⟩) (b := ⟨a₁, ha₁X⟩) (c := ⟨s', hs'X⟩)).mp
      (mem_segment_iff_wbtw.mp ⟨1 - u, u, sub_nonneg.mpr hu1, hu0, sub_add_cancel 1 u, hbu⟩)
    obtain ⟨p₀, v₀, tf, hv₀, htf, hz_eq⟩ := (isStrictCollinearChain_iff z).mp hz
    have hmem : a₁ ∈ segment ℝ s s' ∩ segment ℝ (z j0) (z j_N) :=
      ⟨mem_segment_iff_wbtw.mpr hw, by
        dsimp [a₁]; rw [hz_eq j_p1, hz_eq j0, hz_eq j_N]
        exact (sbtw_of_strictMono_line hv₀ htf (Fin.mk_lt_mk.mpr (by omega))
          hjp1N).wbtw.mem_segment⟩
    rw [hinter, mem_singleton_iff] at hmem; exact absurd (Fin.mk.inj (hz.injective hmem)) (by omega)
  have hv_lt : v < 1 := hv1.lt_of_ne fun h1 ↦ hnot_star_wbtw hsX hs <| by
    rw [h1, sub_self, zero_smul, one_smul, zero_add] at hbu
    exact mem_segment_iff_wbtw.mp ⟨1 - u, u, sub_nonneg.mpr hu1, hu0, sub_add_cancel 1 u, hbu⟩
  have hα : 0 < α := sub_pos.mpr hu_lt
  have hβ : 0 < β := mul_pos hu_pos (sub_pos.mpr hv_lt)
  have hγ : 0 < γ := mul_pos hu_pos hv_pos
  have hαβ : 0 < α + β := add_pos hα hβ
  let c' : EuclideanPlane := (α / (α + β)) • s₁ + (β / (α + β)) • s₁'
  have hc'_seg : c' ∈ openSegment ℝ s₁ s₁' := by
    rw [openSegment_eq_image]
    refine ⟨β / (α + β), ⟨div_pos hβ hαβ, (div_lt_one hαβ).mpr (by linarith)⟩, ?_⟩
    dsimp [c']; rw [show 1 - β / (α + β) = α / (α + β) by field_simp [hαβ.ne']; ring]
  have hs1_ne : s₁ ≠ s₁' := fun h ↦ hss' (Subtype.mk.inj (EquivLike.injective f (Subtype.ext h)))
  have hc'_sbtw_s := sbtw_of_mem_openSegment_ne hs1_ne hc'_seg
  have hc'b₂ : c' ≠ b₂ := fun h ↦ hnc_ssb <| (collinear_affineSpan_pair s₁ s₁').subset fun w hw ↦ by
    have hc'_sp := (affineSpan ℝ ({s₁, s₁'} : Set EuclideanPlane)).convex.segment_subset
      (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
      (openSegment_subset_segment ℝ _ _ hc'_seg)
    rcases hw with rfl | rfl | rfl
    · exact subset_affineSpan ℝ _ (by simp)
    · exact subset_affineSpan ℝ _ (by simp)
    · exact h ▸ hc'_sp
  have hsbtw_c' : Sbtw ℝ c' b₁ b₂ := by
    rw [sbtw_iff_mem_image_Ioo_and_ne]; refine ⟨⟨γ, ⟨hγ, by linarith⟩, ?_⟩, hc'b₂⟩
    rw [AffineMap.lineMap_apply_module, show (1 - γ) = α + β by linarith, hcomb]
    dsimp [c']
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hαβ.ne', mul_div_cancel₀ _ hαβ.ne']
  let z' : Fin (p + q + 1) → EuclideanPlane := fun i ↦
    if hi : i.1 = p then c' else (f ⟨z i, hzX hi⟩).1
  have hz'_p : z' j_p = c' := by simp [z', j_p]
  have hz'_val {i : Fin (p + q + 1)} (hi : i.1 ≠ p) : z' i = (f ⟨z i, hzX hi⟩).1 := by
    simp [z', hi]
  have hz'1 : z' j_p1 = b₁ := hz'_val hjp1_ne
  have hz'2 : z' j_N = b₂ := hz'_val hjN_ne
  have hb₁₂ : b₁ ≠ b₂ := hsbtw_c'.ne_right
  let v₀ := b₂ - b₁; have hv₀ : v₀ ≠ 0 := sub_ne_zero.mpr hb₁₂.symm
  have ha_sbtw {i j k : Fin (p + q + 1)} (hij : i < j) (hjk : j < k) :
      Sbtw ℝ (z i) (z j) (z k) := by
    obtain ⟨p₀, v, tf, hv, htf, hz_eq⟩ := (isStrictCollinearChain_iff z).mp hz
    rw [hz_eq, hz_eq, hz_eq]; exact sbtw_of_strictMono_line hv htf hij hjk
  have hz'_sbtw {i j k : Fin (p + q + 1)} (hi : i.1 ≠ p) (hj : j.1 ≠ p) (hk : k.1 ≠ p)
      (hij : i < j) (hjk : j < k) : Sbtw ℝ (z' i) (z' j) (z' k) := by
    rw [hz'_val hi, hz'_val hj, hz'_val hk]
    exact (f.sbtw_iff (a := ⟨z i, hzX hi⟩) (b := ⟨z j, hzX hj⟩) (c := ⟨z k, hzX hk⟩)).mpr
      (ha_sbtw hij hjk)
  have hz'_span (i : Fin (p + q + 1)) : ∃ r : ℝ, z' i = b₁ + r • v₀ := by
    have hmem_span : z' i ∈ affineSpan ℝ ({b₁, b₂} : Set EuclideanPlane) := by
      rcases lt_trichotomy i.1 p with hip | hip | hip
      · have hs := hz'_sbtw (by omega) hjp1_ne hjN_ne
          (Fin.lt_def.mpr (by dsimp [j_p1]; omega) : i < j_p1) hjp1N
        rw [hz'1, hz'2] at hs
        exact hs.wbtw.collinear.mem_affineSpan_of_mem_of_ne (Or.inr (Or.inl rfl))
          (Or.inr (Or.inr rfl)) (Or.inl rfl) hb₁₂
      · rw [show i = j_p from Fin.ext hip, hz'_p]
        exact hsbtw_c'.wbtw.collinear.mem_affineSpan_of_mem_of_ne (Or.inr (Or.inl rfl))
          (Or.inr (Or.inr rfl)) (Or.inl rfl) hb₁₂
      · rcases eq_or_ne i.1 (p + 1) with hip1 | hip1
        · rw [show i = j_p1 from Fin.ext hip1, hz'1]; exact subset_affineSpan ℝ _ (by simp)
        · rcases eq_or_ne i.1 (p + q) with hipN | hipN
          · rw [show i = j_N from Fin.ext hipN, hz'2]; exact subset_affineSpan ℝ _ (by simp)
          · have hs := hz'_sbtw hjp1_ne (by omega) hjN_ne
              (Fin.lt_def.mpr (by dsimp [j_p1]; omega) : j_p1 < i)
              (Fin.lt_def.mpr (by dsimp [j_N]; omega) : i < j_N)
            rw [hz'1, hz'2] at hs
            exact hs.wbtw.collinear.mem_affineSpan_of_mem_of_ne (Or.inl rfl)
              (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hb₁₂
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem_span
    refine ⟨r, hr.symm.trans ?_⟩
    simp only [v₀, AffineMap.lineMap_apply_module, sub_smul, one_smul, smul_sub]; abel
  let t' : Fin (p + q + 1) → ℝ := fun i ↦ (hz'_span i).choose
  have ht'_eq (i : Fin (p + q + 1)) : z' i = b₁ + t' i • v₀ := (hz'_span i).choose_spec
  have ht'1 : t' j_p1 = 0 := line_coord_unique hv₀ <| by rw [← ht'_eq, hz'1, zero_smul, add_zero]
  have ht'2 : t' j_N = 1 := line_coord_unique hv₀ <| by
    rw [← ht'_eq, hz'2, one_smul]; dsimp [v₀]; abel
  have ht'_c : t' j_p < 0 := by
    have h := hsbtw_c'
    rw [← hz'_p, ← hz'1, ← hz'2, ht'_eq, ht'_eq, ht'_eq, ht'1, ht'2, sbtw_line_iff hv₀] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> linarith
  have ht'_neg {i : Fin (p + q + 1)} (hip : i.1 < p) : t' i < 0 := by
    have h := hz'_sbtw (by omega) hjp1_ne hjN_ne
      (Fin.lt_def.mpr (by dsimp [j_p1]; omega) : i < j_p1) hjp1N
    rw [ht'_eq i, ht'_eq j_p1, ht'_eq j_N, ht'1, ht'2, sbtw_line_iff hv₀] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> linarith
  have ht'_lt_c {i : Fin (p + q + 1)} (hip : i.1 < p) : t' i < t' j_p := by
    by_contra hnot; push Not at hnot
    have hneg := ht'_neg hip; have hden : 0 < -t' j_p := neg_pos.mpr ht'_c
    have hpt : (-t' i / -t' j_p) • c' + ((t' i - t' j_p) / -t' j_p) • b₁ = z' i := by
      rw [← hz'_p, ht'_eq j_p, ht'_eq i]; refine PiLp.ext fun k ↦ ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hden.ne', ht'_c.ne]; ring
    have hz'i_hull : z' i ∈ convexHull ℝ ({s₁, s₁', b₂} : Set EuclideanPlane) :=
      (convex_convexHull ℝ _).segment_subset
        ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (openSegment_subset_segment ℝ _ _ hc'_seg))
        hb₁_hull ⟨-t' i / -t' j_p, (t' i - t' j_p) / -t' j_p,
          div_nonneg (neg_nonneg.mpr hneg.le) hden.le, div_nonneg (by linarith) hden.le,
          by field_simp [hden.ne', ht'_c.ne]; ring, hpt⟩
    have hxi_rch :
        f ⟨z i, hzX (by omega)⟩ ∈ f '' rchOperator _ {⟨s, hsX⟩, ⟨s', hs'X⟩, ⟨a₂, ha₂X⟩} := by
      rw [f.map_rchOperator, mem_rchOperator_iff, image_insert_eq, image_insert_eq, image_pair,
        image_pair]
      convert hz'i_hull using 1; exact (hz'_val (by omega)).symm
    obtain ⟨w, hw, hw_eq⟩ := hxi_rch
    rw [EquivLike.injective f hw_eq, mem_rchOperator_iff, image_insert_eq, image_pair] at hw
    have hopp : perpLin (s' - s) (z i - s) * perpLin (s' - s) (a₂ - s) < 0 := by
      rw [mul_comm]
      refine perpLin_mul_neg_of_mem_openSegment
        (openSegment_eq_image_lineMap ℝ a₂ (z i) ▸
          Sbtw.mem_image_Ioo (ha_sbtw (Fin.lt_def.mpr (by dsimp [j_p]; omega) : i < j_p)
            (Fin.lt_def.mpr (by dsimp [j_p, j_N]; omega) : j_p < j_N)).symm)
        ((collinear_insert_pair_iff hss').mp
          ((mem_segment_iff_wbtw.mp (hinter.symm ▸ mem_singleton c).1).collinear.subset
            fun u hu ↦ by
              rcases hu with rfl | rfl | rfl <;>
                [exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)]))
        (fun h0' ↦ hnc_ssa₂ ((collinear_insert_pair_iff hss').mpr h0'))
    exact not_mem_convexHull_of_opp_sign (perpLin (s' - s)) hopp (fun w hw' ↦ by
      rcases hw' with rfl | rfl | rfl <;>
        [exact Or.inr (by simp); exact Or.inr (perpLin_self _); exact Or.inl rfl]) hw
  have ht'_pos {k : Fin (p + q + 1)} (hkp : p + 1 < k.1) : 0 < t' k := by
    rcases eq_or_ne k.1 (p + q) with hkN | hkN
    · rw [show k = j_N from Fin.ext hkN, ht'2]; exact zero_lt_one
    · have h := hz'_sbtw hjp1_ne (by omega) hjN_ne
        (Fin.lt_def.mpr (by dsimp [j_p1]; omega) : j_p1 < k)
        (Fin.lt_def.mpr (by dsimp [j_N]; omega) : k < j_N)
      rw [ht'_eq j_p1, ht'_eq k, ht'_eq j_N, ht'1, ht'2, sbtw_line_iff hv₀] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have ht'_nonneg {k : Fin (p + q + 1)} (hkp : p < k.1) : 0 ≤ t' k := by
    rcases eq_or_ne k.1 (p + 1) with hk1 | hk1
    · rw [show k = j_p1 from Fin.ext hk1, ht'1]
    · exact (ht'_pos (by omega)).le
  have hmono : StrictMono t' := by
    intro i j hij
    have hij' : i.1 < j.1 := Fin.lt_def.mp hij
    rcases lt_or_ge i.1 p with hip | hip
    · rcases lt_trichotomy j.1 p with hjp | hjp | hjp
      · have h := hz'_sbtw (by omega) (by omega) hjp1_ne hij
          (Fin.lt_def.mpr (by dsimp [j_p1]; omega) : j < j_p1)
        have hjn := ht'_neg hjp; rw [ht'_eq, ht'_eq, ht'_eq, ht'1, sbtw_line_iff hv₀] at h
        rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      · rw [show j = j_p from Fin.ext hjp]; exact ht'_lt_c hip
      · exact (ht'_lt_c hip).trans (ht'_c.trans_le (ht'_nonneg hjp))
    · rcases hip.eq_or_lt with hip_eq | hip_gt
      · rw [show i = j_p from Fin.ext hip_eq.symm]; exact ht'_c.trans_le (ht'_nonneg (by omega))
      · rcases eq_or_ne i.1 (p + 1) with hi1 | hi1
        · rw [show i = j_p1 from Fin.ext hi1, ht'1]; exact ht'_pos (by omega)
        · have hti := ht'_pos (by omega : p + 1 < i.1)
          have h := hz'_sbtw hjp1_ne (by omega) (by omega)
            (Fin.lt_def.mpr (by dsimp [j_p1]; omega) : j_p1 < i) hij
          rw [ht'_eq j_p1, ht'_eq i, ht'_eq j, ht'1, sbtw_line_iff hv₀] at h
          rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  have hz' : IsStrictCollinearChain z' :=
    (isStrictCollinearChain_iff z').mpr ⟨b₁, v₀, t', hv₀, hmono, ht'_eq⟩
  have hz'0N : z' j0 ≠ z' j_N := fun h ↦ absurd (Fin.mk.inj (hz'.injective h)) (by omega)
  have hnc_star {u : EuclideanPlane} (hu : u = s₁ ∨ u = s₁') :
      ¬ Collinear ℝ (insert u (range z')) := fun hcol ↦ hnc_ssb <| by
    have hsp := (hz'.collinear_range.affineSpan_eq_of_ne ⟨j_p1, hz'1⟩ ⟨j_N, hz'2⟩ hb₁₂).symm
    have hne : u ≠ c' := by rcases hu with rfl | rfl <;>
      [exact hc'_sbtw_s.ne_left.symm; exact hc'_sbtw_s.ne_right.symm]
    have hc'_ss := (affineSpan ℝ ({s₁, s₁'} : Set EuclideanPlane)).convex.segment_subset
      (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
      (openSegment_subset_segment ℝ _ _ hc'_seg)
    have h1 : affineSpan ℝ ({s₁, s₁'} : Set EuclideanPlane) =
        affineSpan ℝ ({u, c'} : Set EuclideanPlane) := by
      have hu_ss : u ∈ affineSpan ℝ ({s₁, s₁'} : Set EuclideanPlane) := by
        rcases hu with rfl | rfl <;> exact subset_affineSpan ℝ _ (by simp)
      simpa using ((collinear_affineSpan_pair s₁ s₁').affineSpan_eq_of_ne hu_ss hc'_ss hne).symm
    have h2 : affineSpan ℝ ({b₁, b₂} : Set EuclideanPlane) =
        affineSpan ℝ ({u, c'} : Set EuclideanPlane) := by
      have hu_sp : u ∈ affineSpan ℝ ({b₁, b₂} : Set EuclideanPlane) :=
        hsp ▸ hcol.mem_affineSpan_of_mem_of_ne (Or.inr ⟨j_p1, hz'1⟩)
          (Or.inr ⟨j_N, hz'2⟩) (Or.inl rfl) hb₁₂
      simpa using ((collinear_affineSpan_pair b₁ b₂).affineSpan_eq_of_ne hu_sp
        (hsp ▸ subset_affineSpan ℝ _ ⟨j_p, hz'_p⟩) hne).symm
    exact (collinear_affineSpan_pair b₁ b₂).subset fun x hx ↦ by
      rcases hx with rfl | rfl | rfl <;> [rw [h2, ← h1]; rw [h2, ← h1]; skip] <;>
        exact subset_affineSpan ℝ _ (by simp)
  have hc'_not_Y : c' ∉ Y := by
    intro hc'Y; obtain ⟨x, hx⟩ := EquivLike.surjective f ⟨c', hc'Y⟩
    have hxc : (f x).1 = c' := Subtype.ext_iff.mp hx
    rcases x.2.1 with hxs | hxs' | ⟨i, hi⟩
    · exact hc'_sbtw_s.ne_left (hxc.symm.trans (congrArg (fun u : _ ↦ (f u).1) (Subtype.ext hxs)))
    · exact hc'_sbtw_s.ne_right
        (hxc.symm.trans (congrArg (fun u : _ ↦ (f u).1) (Subtype.ext hxs')))
    · have hip : i.1 ≠ p := fun h ↦ x.2.2 (by rw [← hi, show i = j_p from Fin.ext h]; rfl)
      exact hip (Fin.mk.inj (hz'.injective
        (((hz'_val hip).trans ((congrArg (fun u : _ ↦ (f u).1) (Subtype.ext hi)).trans hxc)).trans
          hz'_p.symm)))
  have hD' : IsDiamondConfigWithCenter p q (insert s₁ (insert s₁' (range z'))) c' := by
    rw [isDiamondConfigWithCenter_iff]
    refine ⟨hpq, z', s₁, s₁', hz', hz'_p.symm, hnc_star (Or.inl rfl),
      hnc_star (Or.inr rfl), ?_, rfl⟩
    refine seg_inter_seg_singleton_of_perp hz'0N
      (fun h0 ↦ notMem_affineSpan_pair_of_not_collinear hz'.collinear_range
        ⟨j0, rfl⟩ ⟨j_N, rfl⟩ hz'0N (hnc_star (Or.inl rfl))
        ((mem_affineSpan_pair_iff_perpLin hz'0N).mpr h0))
      (openSegment_subset_segment ℝ _ _ hc'_seg) ?_
    obtain ⟨p₀, v, tf, hv, htf, hz_eq⟩ := (isStrictCollinearChain_iff z').mp hz'
    rw [← hz'_p, hz_eq j0, hz_eq j_p, hz_eq j_N]
    by_cases hp0 : p = 0
    · rw [show j_p = j0 from Fin.ext (by dsimp [j_p, j0]; exact hp0)]; exact left_mem_segment ℝ _ _
    · exact (sbtw_of_strictMono_line hv htf (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by omega))).wbtw.mem_segment
  rw [isSubdiamondConfig_iff]
  refine ⟨insert s₁ (insert s₁' (range z')), c', hD', ?_⟩
  ext y; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, mem_range]
  constructor
  · intro hy; obtain ⟨x, hx⟩ := EquivLike.surjective f ⟨y, hy⟩
    have hxy : (f x).1 = y := Subtype.ext_iff.mp hx
    refine ⟨?_, fun hyc ↦ hc'_not_Y (hyc ▸ hy)⟩
    rcases x.2.1 with hxs | hxs' | ⟨i, hi⟩
    · exact Or.inl (hxy.symm.trans (congrArg (fun u : _ ↦ (f u).1) (Subtype.ext hxs)))
    · exact Or.inr (Or.inl (hxy.symm.trans (congrArg (fun u : _ ↦ (f u).1) (Subtype.ext hxs'))))
    · have hip : i.1 ≠ p := fun h ↦ x.2.2 (by rw [← hi, show i = j_p from Fin.ext h]; rfl)
      exact Or.inr (Or.inr ⟨i, (hz'_val hip).trans
        ((congrArg (fun u : _ ↦ (f u).1) (Subtype.ext hi)).trans hxy)⟩)
  · rintro ⟨(rfl | rfl | ⟨i, rfl⟩), hyc⟩
    · exact (f ⟨s, hsX⟩).2
    · exact (f ⟨s', hs'X⟩).2
    · by_cases hip : i.1 = p
      · exact absurd (by rw [show i = j_p from Fin.ext hip, hz'_p]) hyc
      · rw [hz'_val hip]; exact (f _).2

theorem ConfigEquiv.isSubdiamondConfig {p q : ℕ} {X Y : Set EuclideanPlane}
    (hXY : ConfigEquiv X Y) (hX : IsSubdiamondConfig p q X) : IsSubdiamondConfig p q Y := by
  rw [configEquiv_def] at hXY; obtain ⟨f⟩ := hXY
  by_cases h11 : p = 1 ∧ q = 1
  · rcases h11 with ⟨rfl, rfl⟩
    exact inConvexPosition_four_isSubdiamond_one_one
      ((configEquiv_def.mpr ⟨f⟩).ncard_eq.symm.trans (by simpa using hX.ncard_eq))
      (f.inConvexPosition_iff.mpr (isSubdiamond_one_one_inConvexPosition hX))
  · have hpq : (p, q) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)) := by
      rw [isSubdiamondConfig_iff] at hX; rcases hX with ⟨_, _, hD, _⟩
      rw [isDiamondConfigWithCenter_iff] at hD; exact hD.1
    have hpq2 : 2 ≤ p + q := by
      simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or] at hpq; omega
    by_cases hq2 : 2 ≤ q
    · exact configIso_isSubdiamond_ge_two hq2 f hX
    · exact (configIso_isSubdiamond_ge_two (by omega) f hX.symm).symm

theorem ConfigEquiv.isSporadicConfig {X Y : Set EuclideanPlane}
    (hXY : ConfigEquiv X Y) (hX : IsSporadicConfig X) : IsSporadicConfig Y := by
  rw [configEquiv_def] at hXY; obtain ⟨f⟩ := hXY
  rw [isSporadicConfig_iff] at hX ⊢
  rcases hX with ⟨a, b, c, a', b', c', hnodup, rfl, hs1, hs2, hs3, hcol⟩
  have ha : a ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane) := by simp
  have hb : b ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane) := by simp
  have hc : c ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane) := by simp
  have ha' : a' ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane) := by simp
  have hb' : b' ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane) := by simp
  have hc' : c' ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane) := by simp
  have hnodup' : ([⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩] :
      List ({a, b, c, a', b', c'} : Set EuclideanPlane)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Subtype.mk.injEq,
      List.nodup_nil, and_true] at hnodup ⊢; simpa using hnodup
  refine ⟨(f ⟨a, ha⟩).1, (f ⟨b, hb⟩).1, (f ⟨c, hc⟩).1, (f ⟨a', ha'⟩).1, (f ⟨b', hb'⟩).1,
    (f ⟨c', hc'⟩).1,
    by simpa using hnodup'.map (Subtype.val_injective.comp (EquivLike.injective f)), ?_,
    (f.sbtw_iff (a := ⟨a, ha⟩) (b := ⟨a', ha'⟩) (c := ⟨c', hc'⟩)).mpr hs1,
    (f.sbtw_iff (a := ⟨b, hb⟩) (b := ⟨b', hb'⟩) (c := ⟨a', ha'⟩)).mpr hs2,
    (f.sbtw_iff (a := ⟨c, hc⟩) (b := ⟨c', hc'⟩) (c := ⟨b', hb'⟩)).mpr hs3, ?_⟩
  · ext y; simp only [mem_insert_iff, mem_singleton_iff]
    refine ⟨fun hy ↦ ?_,
      fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (f _).2⟩
    obtain ⟨x, hx⟩ := EquivLike.surjective f ⟨y, hy⟩
    have hxy : (f x).1 = y := Subtype.ext_iff.mp hx
    rcases x.2 with h1 | h1 | h1 | h1 | h1 | h1 <;>
      [left; (right; left); (right; right; left); (right; right; right; left);
        (right; right; right; right; left); (right; right; right; right; right)] <;>
      exact hxy.symm.trans (congrArg (fun u : _ ↦ (f u).1) (Subtype.ext h1))
  · intro T hTY hTcard hTcol
    let B : Set Y := Subtype.val ⁻¹' T
    let A : Set ({a, b, c, a', b', c'} : Set EuclideanPlane) := EquivLike.inv f '' B
    have hfA : f '' A = B := by
      ext y; simp only [A, mem_image]
      exact ⟨fun ⟨_, ⟨y', hy', h1⟩, h2⟩ ↦ by rwa [← h2, ← h1, EquivLike.apply_inv_apply],
        fun hy ↦ ⟨EquivLike.inv f y, ⟨y, hy, rfl⟩, EquivLike.apply_inv_apply f y⟩⟩
    have hB := image_val_preimage_sub hTY
    have hA_card : 3 ≤ (Subtype.val '' A).encard := by
      rwa [Subtype.val_injective.injOn.encard_image, ← (EquivLike.injective f).injOn.encard_image,
        hfA, ← Subtype.val_injective.injOn.encard_image (s := B), hB]
    have hA_col : Collinear ℝ (Subtype.val '' A) := (f.collinear_iff A).mp (by rwa [hfA, hB])
    have himg {x₁ x₂ x₃ : ({a, b, c, a', b', c'} : Set EuclideanPlane)}
        (hAeq : Subtype.val '' A = {x₁.1, x₂.1, x₃.1}) : T = {(f x₁).1, (f x₂).1, (f x₃).1} := by
      have hA_set : A = {x₁, x₂, x₃} := Subtype.val_injective.image_injective <| by
        simpa only [image_insert_eq, image_singleton] using hAeq
      dsimp only [B] at hfA
      rw [← hB, ← hfA, hA_set]; simp only [image_insert_eq, image_singleton]
    rcases hcol _ (Subtype.coe_image_subset _ _) hA_card hA_col with h1 | h1 | h1
    · exact Or.inl (himg (x₁ := ⟨a, ha⟩) (x₂ := ⟨a', ha'⟩) (x₃ := ⟨c', hc'⟩) h1)
    · exact Or.inr (Or.inl (himg (x₁ := ⟨b, hb⟩) (x₂ := ⟨b', hb'⟩) (x₃ := ⟨a', ha'⟩) h1))
    · exact Or.inr (Or.inr (himg (x₁ := ⟨c, hc⟩) (x₂ := ⟨c', hc'⟩) (x₃ := ⟨b', hb'⟩) h1))

end Invariance

end Papers.arxiv_2407_17210
