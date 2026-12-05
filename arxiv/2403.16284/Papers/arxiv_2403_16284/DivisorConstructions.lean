module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Sophie Hume, "New results
   on non-disjoint and classical strong external difference families", arXiv:2403.16284v1,
   https://arxiv.org/abs/2403.16284v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16284.GroupConstructions

/-!
# Section 4 (Part 2): Divisor-Chunk Constructions and Subgroup Partitions

This file formalizes the cyclic divisor-chunk algorithm and subgroup-partition theorems in
Section 4 (`main.tex:715-803`) of Huczynska and Hume
(`arXiv:2403.16284`):

- `lem_gcd` (`\label{lem:gcd}`, `main.tex:717-728`): difference multiset of `aℤ_n` and `bℤ_n`
  and non-disjoint 2-set GPSEDF obtained when `1 < gcd(a, b)`.
- `chunkAlgStep`, `chunkAlgRow`, `chunkAlg`, `chunkAlg_pos_and_dvd`, `chunkAlg_gcd_dvd`, and
  `thm_AlgGps` (`\label{def:alg}`, `\label{thm:AlgGps}`, `main.tex:732-764`): nondeterministic
  chunk-size algorithm and resulting non-disjoint GPSEDFs in `ZMod n`.
- `cor_3sets` (`\label{thm:3sets}`, `main.tex:768-775`) and `example_3sets` (`\label{ex:3sets}`,
  `main.tex:777-786`): three-set specialization and `ZMod 24` witness with `a = ![4, 6, 8]`.
- `thm_subgroup_partition_gedf` (`main.tex:792-801`): subgroup partitions yield non-disjoint
  GPSEDFs/PSEDFs and classical GEDFs/EDFs that are never strong.
-/

namespace Papers.arxiv_2403_16284

open Finset
open scoped Pointwise

section PrivateHelpers

private lemma finTwo_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma pairwise_disjoint_zmultiples_translates {n a c : ℕ} [NeZero n] (ha : a ∣ n)
    (hca : c ≤ a) :
    Pairwise fun r s : Fin c ↦
      Disjoint
        ((Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a : ZMod n))).image
          (((r.1 : ℕ) : ZMod n) + ·))
        ((Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a : ZMod n))).image
          (((s.1 : ℕ) : ZMod n) + ·)) := by
  suffices aux : ∀ r s : Fin c, r.1 < s.1 → Disjoint
      ((Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a : ZMod n))).image
        (((r.1 : ℕ) : ZMod n) + ·))
      ((Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a : ZMod n))).image
        (((s.1 : ℕ) : ZMod n) + ·)) by
    intro r s hrs
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hrs) with h | h
    · exact aux r s h
    · exact (aux s r h).symm
  intro r s hrs
  rw [Finset.disjoint_left]
  rintro x hxr hxs
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxr
  obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hxs
  have hmem : ((s.1 - r.1 : ℕ) : ZMod n) ∈ AddSubgroup.zmultiples (a : ZMod n) := by
    have : ((s.1 - r.1 : ℕ) : ZMod n) = u - v := by
      rw [Nat.cast_sub hrs.le]; linear_combination heq
    rw [this]
    exact (AddSubgroup.zmultiples (a : ZMod n)).sub_mem
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  rw [mem_zmultiples_natCast_iff_dvd ha, ZMod.val_natCast,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega) (Nat.le_of_dvd (NeZero.pos n) ha))] at hmem
  have := Nat.le_of_dvd (by omega) hmem
  omega

private lemma biUnion_range_zmultiples_val {n a c : ℕ} [NeZero n] (ha : a ∣ n) (hca : c ≤ a) :
    ((Finset.range c).biUnion fun r : ℕ ↦
      (Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a : ZMod n))).image
        (((r : ℕ) : ZMod n) + ·)).val =
      ∑ r : Fin c, (Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a : ZMod n))).val.map
        (((r.1 : ℕ) : ZMod n) + ·) := by
  let Ha := Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a : ZMod n))
  let F : Fin c → Finset (ZMod n) := fun r ↦ Ha.image (((r.1 : ℕ) : ZMod n) + ·)
  have hrew : ((Finset.range c).biUnion fun r : ℕ ↦ Ha.image (((r : ℕ) : ZMod n) + ·)) =
      (Finset.univ : Finset (Fin c)).biUnion F := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and]
    exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨⟨r, hr⟩, h⟩, fun ⟨r, h⟩ ↦ ⟨r.1, r.2, h⟩⟩
  have hdisj := pairwise_disjoint_zmultiples_translates ha hca
  have hmap (r : Fin c) : (F r).val = Ha.val.map (((r.1 : ℕ) : ZMod n) + ·) := by
    let emb : ZMod n ↪ ZMod n := ⟨(((r.1 : ℕ) : ZMod n) + ·), add_right_injective _⟩
    have himg : F r = Ha.map emb := (Finset.map_eq_image emb Ha).symm
    rw [himg, Finset.map_val]; rfl
  rw [hrew]
  refine Multiset.ext.mpr fun x ↦ ?_
  rw [Multiset.count_sum']; dsimp only [Ha] at hmap; simp_rw [← hmap]
  by_cases hx : x ∈ (Finset.univ : Finset (Fin c)).biUnion F
  · obtain ⟨r₀, _, hxr₀⟩ := Finset.mem_biUnion.mp hx
    rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hx, Finset.sum_eq_single r₀]
    · exact (Multiset.count_eq_one_of_mem (Finset.nodup _) hxr₀).symm
    · intro r _ hrr₀
      exact Multiset.count_eq_zero.mpr (Finset.disjoint_left.mp (hdisj hrr₀.symm) hxr₀)
    · intro hnr₀; exact absurd (Finset.mem_univ r₀) hnr₀
  · rw [Multiset.count_eq_zero.mpr hx]
    exact (Finset.sum_eq_zero fun r _ ↦ Multiset.count_eq_zero.mpr fun hxr ↦
      hx (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hxr⟩)).symm

private lemma biUnion_range_zmultiples_card {n a c : ℕ} [NeZero n] (ha : a ∣ n) (hca : c ≤ a) :
    #((Finset.range c).biUnion fun r : ℕ ↦
      (Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a : ZMod n))).image
        (((r : ℕ) : ZMod n) + ·)) = c * (n / a) := by
  rw [← Finset.card_val, biUnion_range_zmultiples_val ha hca, Multiset.card_sum]
  simp_rw [Multiset.card_map, Finset.card_val, card_filter_addSubgroup, card_zmultiples_of_dvd ha,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma addDiffCount_zmultiples_pair {n a b : ℕ} [NeZero n] (ha : a ∣ n) (hb : b ∣ n)
    (g : ZMod n) :
    Finset.addDiffCount
        (Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a : ZMod n)))
        (Finset.univ.filter (· ∈ AddSubgroup.zmultiples (b : ZMod n))) g =
      if g ∈ AddSubgroup.zmultiples ((Nat.gcd a b : ℕ) : ZMod n) then n / Nat.lcm a b else 0 := by
  classical
  let d := Nat.gcd a b; let l := Nat.lcm a b
  let Ha_sub := AddSubgroup.zmultiples (a : ZMod n)
  let Hb_sub := AddSubgroup.zmultiples (b : ZMod n)
  let Hd_sub := AddSubgroup.zmultiples (d : ZMod n)
  let Hl_sub := AddSubgroup.zmultiples (l : ZMod n)
  have hd_dvd : d ∣ n := (Nat.gcd_dvd_left a b).trans ha
  have hl_dvd : l ∣ n := Nat.lcm_dvd ha hb
  have ha_pos := Nat.pos_of_dvd_of_pos ha (NeZero.pos n)
  have hb_pos := Nat.pos_of_dvd_of_pos hb (NeZero.pos n)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha_pos
  have hl_pos : 0 < l := Nat.lcm_pos ha_pos hb_pos
  have hinf : Ha_sub ⊓ Hb_sub = Hl_sub := by
    ext x
    simp only [AddSubgroup.mem_inf, Ha_sub, Hb_sub, Hl_sub,
      mem_zmultiples_natCast_iff_dvd ha, mem_zmultiples_natCast_iff_dvd hb,
      mem_zmultiples_natCast_iff_dvd hl_dvd]
    exact Nat.lcm_dvd_iff.symm
  have hinf_card : Nat.card ↥(Ha_sub ⊓ Hb_sub) = n / l := by
    rw [hinf]; exact card_zmultiples_of_dvd hl_dvd
  have hcomm : (Ha_sub : Set (ZMod n)) + (Hb_sub : Set (ZMod n)) =
      (Hb_sub : Set (ZMod n)) + (Ha_sub : Set (ZMod n)) := by
    ext x; simp only [Set.mem_add]
    exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, add_comm v u ▸ h⟩,
      fun ⟨v, hv, u, hu, h⟩ ↦ ⟨u, hu, v, hv, add_comm u v ▸ h⟩⟩
  have hsum_eq : (Ha_sub : Set (ZMod n)) + (Hb_sub : Set (ZMod n)) = (Hd_sub : Set (ZMod n)) := by
    obtain ⟨L, hL⟩ := (lem_add_group_theory Ha_sub Hb_sub).1.mpr hcomm
    have hle : L ≤ Hd_sub := fun x hx ↦ by
      rcases Set.mem_add.mp (hL ▸ SetLike.mem_coe.mpr hx) with ⟨u, hu, v, hv, rfl⟩
      exact Hd_sub.add_mem
        ((mem_zmultiples_natCast_iff_dvd hd_dvd u).mpr
          ((Nat.gcd_dvd_left a b).trans ((mem_zmultiples_natCast_iff_dvd ha u).mp hu)))
        ((mem_zmultiples_natCast_iff_dvd hd_dvd v).mpr
          ((Nat.gcd_dvd_right a b).trans ((mem_zmultiples_natCast_iff_dvd hb v).mp hv)))
    have hmul_card : (n / d) * (n / l) = (n / a) * (n / b) :=
      Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hd_pos hl_pos) <| by
        calc (n / d) * (n / l) * (d * l) = ((n / d) * d) * ((n / l) * l) := by ring
          _ = n * n := by rw [Nat.div_mul_cancel hd_dvd, Nat.div_mul_cancel hl_dvd]
          _ = ((n / a) * a) * ((n / b) * b) := by
              rw [Nat.div_mul_cancel ha, Nat.div_mul_cancel hb]
          _ = (n / a) * (n / b) * (a * b) := by ring
          _ = (n / a) * (n / b) * (d * l) := by rw [Nat.gcd_mul_lcm a b]
    have hnl_pos : 0 < n / l := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hl_dvd) hl_pos
    have hL_card : Nat.card L = Nat.card Hd_sub := by
      have hgt := (lem_add_group_theory Ha_sub Hb_sub).2.2.1.2
      have heq : Nat.card ↥(L : Set (ZMod n)) = Nat.card L := rfl
      rw [← hL, heq] at hgt
      rw [hgt, card_zmultiples_of_dvd ha, card_zmultiples_of_dvd hb, hinf_card,
        card_zmultiples_of_dvd hd_dvd, ← hmul_card, Nat.mul_div_cancel _ hnl_pos]
    rw [← hL, AddSubgroup.eq_of_le_of_card_ge hle hL_card.ge]
  split_ifs with hg
  · have hto : ∀ H : AddSubgroup (ZMod n),
        Finset.univ.filter (· ∈ H) = (H : Set (ZMod n)).toFinset := fun H ↦ by ext x; simp
    rw [hto Ha_sub, hto Hb_sub, Finset.addDiffCount_eq_card_filter_sub,
      card_filter_sub_eq_add_addSubgroup]
    have hg_add : g ∈ (Ha_sub : Set (ZMod n)) + (Hb_sub : Set (ZMod n)) :=
      hsum_eq ▸ SetLike.mem_coe.mpr hg
    rw [((lem_add_group_theory Ha_sub Hb_sub).2.1 g hg_add).2, hinf_card]
  · by_contra hne
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.addDiffCount_pos_iff.mp (Nat.pos_of_ne_zero hne)
    rw [Finset.mem_filter] at hx hy
    have hg_add : g ∈ (Ha_sub : Set (ZMod n)) + (Hb_sub : Set (ZMod n)) :=
      ⟨x, hx.2, -y, Hb_sub.neg_mem hy.2, by simpa [sub_eq_add_neg] using hxy⟩
    exact hg (SetLike.mem_coe.mp (hsum_eq ▸ hg_add))

private lemma addDiffCount_biUnion_range_zmultiples {n a b c : ℕ} [NeZero n]
    (ha : a ∣ n) (hb : b ∣ n) (hca : c ≤ a) (hdc : Nat.gcd a b ∣ c) (g : ZMod n) :
    Finset.addDiffCount
        ((Finset.range c).biUnion fun r : ℕ ↦
          (Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a : ZMod n))).image
            (((r : ℕ) : ZMod n) + ·))
        (Finset.univ.filter (· ∈ AddSubgroup.zmultiples (b : ZMod n))) g =
      (c / Nat.gcd a b) * (n / Nat.lcm a b) := by
  let d := Nat.gcd a b
  let Hd_sub := AddSubgroup.zmultiples (d : ZMod n)
  have ha_pos := Nat.pos_of_dvd_of_pos ha (NeZero.pos n)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha_pos
  have hd_dvd_n : d ∣ n := (Nat.gcd_dvd_left a b).trans ha
  have hdn : d ≤ n := Nat.le_of_dvd (NeZero.pos n) hd_dvd_n
  rw [Finset.addDiffCount_eq_multiset_addDiffCount,
    biUnion_range_zmultiples_val ha hca, Multiset.addDiffCount_sum_left]
  simp_rw [Multiset.addDiffCount_map_add_left_left, ← Finset.addDiffCount_eq_multiset_addDiffCount,
    addDiffCount_zmultiples_pair ha hb]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
  congr 1
  let r₀ : ℕ := g.val % d
  have hr₀_lt : r₀ < d := Nat.mod_lt g.val hd_pos
  have hmul_mem : ∀ m : ℕ, ((d * m : ℕ) : ZMod n) ∈ Hd_sub := fun m ↦
    AddSubgroup.mem_zmultiples_iff.mpr ⟨(m : ℤ), by push_cast; simp [zsmul_eq_mul, mul_comm]⟩
  have hdecomp : ∀ x : ZMod n, x = ((d * (x.val / d) : ℕ) : ZMod n) + ((x.val % d : ℕ) : ZMod n) :=
    fun x ↦ by
      calc x = ((x.val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val x).symm
        _ = ((d * (x.val / d) + x.val % d : ℕ) : ZMod n) := by rw [Nat.div_add_mod]
        _ = _ := by push_cast; rfl
  have hadd_iff : ∀ u v : ZMod n, u ∈ Hd_sub → (u + v ∈ Hd_sub ↔ v ∈ Hd_sub) := fun u v hu ↦
    ⟨fun huv ↦ by simpa using Hd_sub.sub_mem huv hu, fun hv ↦ Hd_sub.add_mem hu hv⟩
  have hlt_eq : ∀ u v : ℕ, u < d → v < d → u ≤ v →
      (((v : ZMod n) - (u : ZMod n)) ∈ Hd_sub) → u = v := fun u v hu hv huv hmem ↦ by
    have hsub : ((v - u : ℕ) : ZMod n) ∈ Hd_sub := by rwa [Nat.cast_sub huv]
    rw [mem_zmultiples_natCast_iff_dvd hd_dvd_n, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : v - u < n)] at hsub
    by_contra hne
    have : d ≤ v - u := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.sub_ne_zero_of_lt (by omega))) hsub
    omega
  have hmem_iff : ∀ r : Fin c, (-(((r.1 : ℕ) : ZMod n)) + g ∈ Hd_sub) ↔ r.1 % d = r₀ := by
    intro r
    have hr_decomp : ((r.1 : ℕ) : ZMod n) =
        ((d * (r.1 / d) : ℕ) : ZMod n) + ((r.1 % d : ℕ) : ZMod n) := by
      conv_lhs => rw [← Nat.div_add_mod r.1 d]
      push_cast; rfl
    have heq : -(((r.1 : ℕ) : ZMod n)) + g =
        (((d * (g.val / d) : ℕ) : ZMod n) - ((d * (r.1 / d) : ℕ) : ZMod n)) +
          (((r₀ : ℕ) : ZMod n) - ((r.1 % d : ℕ) : ZMod n)) := by
      conv_lhs => rw [hdecomp g, hr_decomp]
      abel
    rw [heq, hadd_iff _ _ (Hd_sub.sub_mem (hmul_mem _) (hmul_mem _))]
    have hr_lt : r.1 % d < d := Nat.mod_lt r.1 hd_pos
    refine ⟨fun hmem ↦ ?_, fun heq' ↦ by rw [heq', sub_self]; exact Hd_sub.zero_mem⟩
    rcases le_or_gt (r.1 % d) r₀ with hle | hlt
    · exact hlt_eq _ _ hr_lt hr₀_lt hle hmem
    · have hneg : ((r.1 % d : ℕ) : ZMod n) - ((r₀ : ℕ) : ZMod n) ∈ Hd_sub := by
        have h := Hd_sub.neg_mem hmem
        rwa [show -(((r₀ : ℕ) : ZMod n) - ((r.1 % d : ℕ) : ZMod n)) =
          ((r.1 % d : ℕ) : ZMod n) - ((r₀ : ℕ) : ZMod n) by abel] at h
      exact (hlt_eq _ _ hr₀_lt hr_lt hlt.le hneg).symm
  have hqc : d * (c / d) = c := Nat.mul_div_cancel' hdc
  symm
  rw [← Fintype.card_fin (c / d), ← Finset.card_univ]
  refine Finset.card_bij (fun k _ ↦ ⟨d * k.1 + r₀, by
      have hk1 : k.1 + 1 ≤ c / d := k.2
      have hmul : d * (k.1 + 1) ≤ d * (c / d) := Nat.mul_le_mul_left d hk1
      linarith [hqc]⟩) ?_ ?_ ?_
  · intro k _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt : d * k.1 + r₀ < c := by
      have hk1 : k.1 + 1 ≤ c / d := k.2
      have hmul : d * (k.1 + 1) ≤ d * (c / d) := Nat.mul_le_mul_left d hk1
      linarith [hqc]
    exact (hmem_iff ⟨d * k.1 + r₀, hlt⟩).mpr (by
      dsimp only; rw [mul_comm d k.1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₀_lt])
  · intro k₁ _ k₂ _ heq
    have hv : d * k₁.1 + r₀ = d * k₂.1 + r₀ := congrArg Fin.val heq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd_pos (Nat.add_right_cancel hv))
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [hmem_iff] at hr
    have hk_lt : r.1 / d < c / d := Nat.div_lt_of_lt_mul (hqc.symm ▸ r.2)
    refine ⟨⟨r.1 / d, hk_lt⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp only; rw [← hr, Nat.div_add_mod]

private lemma foldl_preserves {α β : Type*} (P : α → Prop) (f : α → β → α)
    (hf : ∀ acc b, P acc → P (f acc b)) :
    ∀ (l : List β) (init : α), P init → P (l.foldl f init) := fun l ↦ by
  induction l with
  | nil => intro init h; exact h
  | cons b l ih => intro init h; exact ih (f init b) (hf init b h)

private lemma foldl_dvd_self {β γ : Type*} (f : (γ → ℕ) → β → γ → ℕ)
    (hf : ∀ acc b x, acc x ∣ f acc b x) :
    ∀ (l : List β) (init : γ → ℕ) (x : γ), init x ∣ l.foldl f init x := fun l ↦ by
  induction l with
  | nil => intro init x; exact dvd_refl _
  | cons b l ih => intro init x; exact (hf init b x).trans (ih (f init b) x)

private lemma foldl_dvd_of_mem {β γ : Type*} {d : ℕ} {k : γ} {y₀ : β}
    (f : (γ → ℕ) → β → γ → ℕ) (hf : ∀ acc b x, acc x ∣ f acc b x)
    (hy₀ : ∀ acc, d ∣ f acc y₀ k) :
    ∀ (l : List β) (init : γ → ℕ), y₀ ∈ l → d ∣ l.foldl f init k := fun l ↦ by
  induction l with
  | nil => intro _ hmem; simp at hmem
  | cons b l ih =>
    intro init hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact (hy₀ init).trans (foldl_dvd_self f hf l (f init y₀) k)
    · exact ih (f init b) hmem'

end PrivateHelpers

public section

/-! ### GCD Lemma and Chunk Algorithm Construction (`lem:gcd`, `def:alg`, `thm:AlgGps`) -/

/-- Lemma (`\label{lem:gcd}`, `main.tex:717-728`): for `1 ≤ n` and distinct divisors `a, b ∣ n`
with `d = gcd(a, b)` and `l = lcm(a, b)`, `(i)` `Δ(aℤ_n, bℤ_n)` comprises `n / l` copies of `dℤ_n`;
`(ii)` if `1 < d`, expanding either block by `0..d-1` translates yields a `2`-set non-disjoint
GPSEDF with `λ = n / l`; and `Ha ≠ Hb`. -/
theorem lem_gcd {n a b : ℕ} (hn : 1 ≤ n) (ha : a ∣ n) (hb : b ∣ n) (hab : a ≠ b) :
    let _ : NeZero n := ⟨by omega⟩
    let d := Nat.gcd a b
    let l := Nat.lcm a b
    let Ha : Finset (ZMod n) := Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a : ZMod n))
    let Hb : Finset (ZMod n) := Finset.univ.filter (· ∈ AddSubgroup.zmultiples (b : ZMod n))
    let Hd : Finset (ZMod n) := Finset.univ.filter (· ∈ AddSubgroup.zmultiples (d : ZMod n))
    (∀ g : ZMod n, Finset.addDiffCount Ha Hb g = if g ∈ Hd then n / l else 0) ∧
      (1 < d →
        let Sa : Finset (ZMod n) :=
          (Finset.range d).biUnion fun r : ℕ ↦ Ha.image (((r : ℕ) : ZMod n) + ·)
        let Sb : Finset (ZMod n) :=
          (Finset.range d).biUnion fun r : ℕ ↦ Hb.image (((r : ℕ) : ZMod n) + ·)
        (∀ g : ZMod n, Finset.addDiffCount Sa Hb g = n / l) ∧
          (∀ g : ZMod n, Finset.addDiffCount Ha Sb g = n / l) ∧
          IsNonDisjointGPSEDF n 2 ![d * (n / a), n / b] ![Sa, Hb] ∧
          IsNonDisjointGPSEDF n 2 ![n / a, d * (n / b)] ![Ha, Sb]) ∧
      Ha ≠ Hb := by
  intro _ d l Ha Hb Hd
  have hpart1 : ∀ g : ZMod n,
      Finset.addDiffCount Ha Hb g = if g ∈ Hd then n / l else 0 := fun g ↦ by
    dsimp only [d, l, Hd]; rw [addDiffCount_zmultiples_pair ha hb g]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have ha_pos := Nat.pos_of_dvd_of_pos ha hn
  have hb_pos := Nat.pos_of_dvd_of_pos hb hn
  have hcard_Ha : #Ha = n / a := by rw [card_filter_addSubgroup]; exact card_zmultiples_of_dvd ha
  have hcard_Hb : #Hb = n / b := by rw [card_filter_addSubgroup]; exact card_zmultiples_of_dvd hb
  have hne_sets : Ha ≠ Hb := fun heq ↦ hab <| by
    have hdiv : n / a = n / b := by rw [← hcard_Ha, ← hcard_Hb, heq]
    have hna_pos : 0 < n / a := Nat.div_pos (Nat.le_of_dvd hn ha) ha_pos
    have hmul : (n / a) * a = (n / a) * b := by
      rw [Nat.div_mul_cancel ha, hdiv, Nat.div_mul_cancel hb]
    exact Nat.eq_of_mul_eq_mul_left hna_pos hmul
  refine ⟨hpart1, fun _hd1 ↦ ?_, hne_sets⟩
  intro Sa Sb
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha_pos
  have hd_le_a : d ≤ a := Nat.le_of_dvd ha_pos (Nat.gcd_dvd_left a b)
  have hd_le_b : d ≤ b := Nat.le_of_dvd hb_pos (Nat.gcd_dvd_right a b)
  have hdiff_Sa : ∀ g : ZMod n, Finset.addDiffCount Sa Hb g = n / l := fun g ↦ by
    simpa only [d, l, Nat.div_self hd_pos, one_mul] using
      addDiffCount_biUnion_range_zmultiples ha hb hd_le_a (dvd_refl d) g
  have hdiff_Sb : ∀ g : ZMod n, Finset.addDiffCount Ha Sb g = n / l := fun g ↦ by
    rw [← neg_neg g, Finset.addDiffCount_neg_comm]
    simpa only [d, l, Nat.gcd_comm b a, Nat.lcm_comm b a, Nat.div_self hd_pos, one_mul] using
      addDiffCount_biUnion_range_zmultiples hb ha hd_le_b (Nat.gcd_comm b a ▸ dvd_refl d) (-g)
  have hcard_Sa : #Sa = d * (n / a) := biUnion_range_zmultiples_card ha hd_le_a
  have hcard_Sb : #Sb = d * (n / b) := biUnion_range_zmultiples_card hb hd_le_b
  have mk2 : ∀ {kA kB : ℕ} {A B : Finset (ZMod n)}, #A = kA → #B = kB →
      (∀ g : ZMod n, Finset.addDiffCount A B g = n / l) →
      IsNonDisjointGPSEDF n 2 ![kA, kB] ![A, B] := by
    intro kA kB A B hA hB hdiff
    refine IsNonDisjointGPSEDF.of_const (ZMod.card n) (Fintype.card_fin 2)
      (fun i ↦ by fin_cases i <;> [exact hA; exact hB]) fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact ⟨n / l, hdiff⟩ |
      exact ⟨n / l, fun g ↦ by
        change Finset.addDiffCount B A g = n / l
        rw [← neg_neg g, Finset.addDiffCount_neg_comm, hdiff (-g)]⟩
  exact ⟨hdiff_Sa, hdiff_Sb, mk2 hcard_Sa hcard_Hb hdiff_Sa, mk2 hcard_Ha hcard_Sb hdiff_Sb⟩

/-- Single nondeterministic update step of the chunk algorithm (`\label{def:alg}`,
`main.tex:732-746`): when `i < j`, updates `ch i` (if `choice i j h = true`) or `ch j`
(if `choice i j h = false`) by taking `lcm` with `gcd(a i, a j)`. -/
def chunkAlgStep {m : ℕ} (choice : ∀ i j : Fin m, i < j → Bool) (a : Fin m → ℕ)
    (ch : Fin m → ℕ) (i j : Fin m) : Fin m → ℕ :=
  if h : i < j then
    let k := if choice i j h then i else j
    Function.update ch k (Nat.lcm (ch k) (Nat.gcd (a i) (a j)))
  else ch

theorem chunkAlgStep_def {m : ℕ} (choice : ∀ i j : Fin m, i < j → Bool) (a : Fin m → ℕ)
    (ch : Fin m → ℕ) (i j : Fin m) :
    chunkAlgStep choice a ch i j =
      if h : i < j then
        let k := if choice i j h then i else j
        Function.update ch k (Nat.lcm (ch k) (Nat.gcd (a i) (a j)))
      else ch := by
  rfl

/-- Inner loop pass `j = 0, ..., m - 1` for fixed `i` in `chunkAlg`. -/
def chunkAlgRow {m : ℕ} (choice : ∀ i j : Fin m, i < j → Bool) (a : Fin m → ℕ)
    (i : Fin m) (ch : Fin m → ℕ) : Fin m → ℕ :=
  (List.finRange m).foldl (fun acc j ↦ chunkAlgStep choice a acc i j) ch

theorem chunkAlgRow_def {m : ℕ} (choice : ∀ i j : Fin m, i < j → Bool) (a : Fin m → ℕ)
    (i : Fin m) (ch : Fin m → ℕ) :
    chunkAlgRow choice a i ch =
      (List.finRange m).foldl (fun acc j ↦ chunkAlgStep choice a acc i j) ch := by
  rfl

/-- Chunk sizes `chunk(a_i)` of `\label{def:alg}` (`main.tex:732-746`), parameterized by
`choice : ∀ i j : Fin m, i < j → Bool` (`true` picks `i`, `false` picks `j`). -/
def chunkAlg {m : ℕ} (choice : ∀ i j : Fin m, i < j → Bool) (a : Fin m → ℕ) : Fin m → ℕ :=
  (List.finRange m).foldl (fun acc i ↦ chunkAlgRow choice a i acc) (fun _ ↦ 1)

theorem chunkAlg_def {m : ℕ} (choice : ∀ i j : Fin m, i < j → Bool) (a : Fin m → ℕ) :
    chunkAlg choice a =
      (List.finRange m).foldl (fun acc i ↦ chunkAlgRow choice a i acc) (fun _ ↦ 1) := by
  rfl

private lemma chunkAlgStep_dvd_self {m : ℕ} (choice : ∀ i j : Fin m, i < j → Bool)
    (a ch : Fin m → ℕ) (i j x : Fin m) :
    ch x ∣ chunkAlgStep choice a ch i j x := by
  dsimp only [chunkAlgStep]
  split_ifs with h hc
  · by_cases hx : x = i
    · subst hx; rw [Function.update_self]; exact Nat.dvd_lcm_left _ _
    · rw [Function.update_of_ne hx]
  · by_cases hx : x = j
    · subst hx; rw [Function.update_self]; exact Nat.dvd_lcm_left _ _
    · rw [Function.update_of_ne hx]
  · exact dvd_refl _

/-- Every output `chunkAlg choice a i` is positive and divides `a i` when `∀ i, 0 < a i`. -/
theorem chunkAlg_pos_and_dvd {m : ℕ} (choice : ∀ i j : Fin m, i < j → Bool) (a : Fin m → ℕ)
    (ha : ∀ i : Fin m, 0 < a i) :
    ∀ i : Fin m, 0 < chunkAlg choice a i ∧ chunkAlg choice a i ∣ a i := by
  have hstep : ∀ i j ch, (∀ r, 0 < ch r ∧ ch r ∣ a r) →
      ∀ r, 0 < chunkAlgStep choice a ch i j r ∧ chunkAlgStep choice a ch i j r ∣ a r := by
    intro i j ch hch r
    dsimp only [chunkAlgStep]
    split_ifs with hij hc
    · by_cases hr : r = i
      · rw [hr, Function.update_self]
        exact ⟨Nat.lcm_pos (hch i).1 (Nat.gcd_pos_of_pos_left _ (ha i)),
          Nat.lcm_dvd (hch i).2 (Nat.gcd_dvd_left _ _)⟩
      · rw [Function.update_of_ne hr]; exact hch r
    · by_cases hr : r = j
      · rw [hr, Function.update_self]
        exact ⟨Nat.lcm_pos (hch j).1 (Nat.gcd_pos_of_pos_left _ (ha i)),
          Nat.lcm_dvd (hch j).2 (Nat.gcd_dvd_right _ _)⟩
      · rw [Function.update_of_ne hr]; exact hch r
    · exact hch r
  have hrow : ∀ i ch, (∀ r, 0 < ch r ∧ ch r ∣ a r) →
      ∀ r, 0 < chunkAlgRow choice a i ch r ∧ chunkAlgRow choice a i ch r ∣ a r := fun i ↦
    foldl_preserves (fun ch ↦ ∀ r, 0 < ch r ∧ ch r ∣ a r) _ (fun acc j ↦ hstep i j acc) _
  exact foldl_preserves (fun ch ↦ ∀ r, 0 < ch r ∧ ch r ∣ a r) _ (fun acc i ↦ hrow i acc) _ _
    fun r ↦ ⟨Nat.one_pos, one_dvd _⟩

/-- For `i < j`, `gcd(a i, a j)` divides the chosen endpoint `chunkAlg choice a i` or
`chunkAlg choice a j` (`main.tex:758`). -/
theorem chunkAlg_gcd_dvd {m : ℕ} (choice : ∀ i j : Fin m, i < j → Bool) (a : Fin m → ℕ)
    {i j : Fin m} (hij : i < j) :
    (choice i j hij = true → Nat.gcd (a i) (a j) ∣ chunkAlg choice a i) ∧
      (choice i j hij = false → Nat.gcd (a i) (a j) ∣ chunkAlg choice a j) := by
  have hrow_hit : ∀ k, (∀ acc, Nat.gcd (a i) (a j) ∣ chunkAlgStep choice a acc i j k) →
      ∀ acc, Nat.gcd (a i) (a j) ∣ chunkAlgRow choice a i acc k := fun k hstep acc ↦
    foldl_dvd_of_mem (fun a' j' ↦ chunkAlgStep choice a a' i j')
      (fun a' j' y ↦ chunkAlgStep_dvd_self choice a a' i j' y) hstep (List.finRange m) acc
      (List.mem_finRange j)
  have hmain : ∀ k, (∀ acc, Nat.gcd (a i) (a j) ∣ chunkAlgStep choice a acc i j k) →
      Nat.gcd (a i) (a j) ∣ chunkAlg choice a k := fun k hstep ↦
    foldl_dvd_of_mem (fun a' i' ↦ chunkAlgRow choice a i' a')
      (fun a' i' y ↦ foldl_dvd_self _ (fun c j' ↦ chunkAlgStep_dvd_self choice a c i' j')
        (List.finRange m) a' y)
      (hrow_hit k hstep) (List.finRange m) (fun _ ↦ 1) (List.mem_finRange i)
  refine ⟨fun ht ↦ hmain i fun acc ↦ ?_, fun hf ↦ hmain j fun acc ↦ ?_⟩
  · simp [chunkAlgStep, hij, ht, Nat.dvd_lcm_right]
  · simp [chunkAlgStep, hij, hf, Nat.dvd_lcm_right]

/-- Theorem (`\label{thm:AlgGps}`, `main.tex:748-764`): for `1 ≤ n`, distinct divisors
`a : Fin m → ℕ` of `n`, and any `choice`, `H i = ⋃_{r < ch i} (r + a_i ℤ_n)` forms a
non-disjoint `(n, m; fun i ↦ (n / a i) * ch i)`-GPSEDF in `ZMod n` with
`λ_{i,j} = (n * ch i * ch j) / (a i * a j)`, and base subgroups `a_i ℤ_n` are distinct. -/
theorem thm_AlgGps {n m : ℕ} (hn : 1 ≤ n) (a : Fin m → ℕ) (ha_inj : Function.Injective a)
    (ha_dvd : ∀ i : Fin m, a i ∣ n) (choice : ∀ i j : Fin m, i < j → Bool) :
    let _ : NeZero n := ⟨by omega⟩
    let ch := chunkAlg choice a
    let H : Fin m → Finset (ZMod n) := fun i ↦
      (Finset.range (ch i)).biUnion fun r : ℕ ↦
        (Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a i : ZMod n))).image
          (((r : ℕ) : ZMod n) + ·)
    IsNonDisjointGPSEDF n m (fun i ↦ (n / a i) * ch i) H ∧
      (∀ ⦃i j : Fin m⦄, i ≠ j →
        Finset.gpsedfLambdaMatrix n (fun i ↦ (n / a i) * ch i) i j =
          (n * ch i * ch j) / (a i * a j)) ∧
      Function.Injective (fun i : Fin m ↦ AddSubgroup.zmultiples (a i : ZMod n)) := by
  intro _ ch H
  have ha_pos : ∀ i : Fin m, 0 < a i := fun i ↦ Nat.pos_of_dvd_of_pos (ha_dvd i) hn
  have hch := chunkAlg_pos_and_dvd choice a ha_pos
  have hch_le : ∀ i : Fin m, ch i ≤ a i := fun i ↦ Nat.le_of_dvd (ha_pos i) (hch i).2
  have hcard : ∀ i : Fin m, #(H i) = (n / a i) * ch i := fun i ↦ by
    rw [biUnion_range_zmultiples_card (ha_dvd i) (hch_le i), mul_comm]
  have hpair_of : ∀ i j : Fin m, Nat.gcd (a i) (a j) ∣ ch i →
      ∃ lam : ℕ, ∀ g : ZMod n, Finset.addDiffCount (H i) (H j) g = lam := by
    intro i j hdvd
    let Hb := Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a j : ZMod n))
    have hconst := addDiffCount_biUnion_range_zmultiples (ha_dvd i) (ha_dvd j) (hch_le i) hdvd
    have h2 : IsNonDisjointGPSEDF n 2 ![#(H i), #Hb] ![H i, Hb] :=
      IsNonDisjointGPSEDF.of_const (ZMod.card n) (Fintype.card_fin 2)
        (fun r ↦ by fin_cases r <;> rfl) fun r s hrs ↦ by
          fin_cases r <;> fin_cases s <;> first | exact absurd rfl hrs | exact ⟨_, hconst⟩ |
            exact ⟨_, fun g ↦ by
              change Finset.addDiffCount Hb (H i) g = _
              rw [← neg_neg g, Finset.addDiffCount_neg_comm, hconst (-g)]⟩
    have htr := thm_combinations_finset_translates h2 1
      (fun r : Fin (ch j) ↦ ((r.1 : ℕ) : ZMod n))
      (pairwise_disjoint_zmultiples_translates (ha_dvd j) (hch_le j))
    have hHj_eq : (Finset.univ : Finset (Fin (ch j))).biUnion
        (fun r : Fin (ch j) ↦ Hb.image (((r.1 : ℕ) : ZMod n) + ·)) = H j := by
      ext x; simp only [H, Hb, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.1, r.2, hr⟩, fun ⟨r, hr, h⟩ ↦ ⟨⟨r, hr⟩, h⟩⟩
    rw [isNonDisjointGPSEDF_iff] at htr
    refine ⟨(#(H i) * (ch j * #Hb)) / n, fun g ↦ ?_⟩
    have h01 := htr.2.2.2 Fin.zero_ne_one g
    rw [Function.update_of_ne Fin.zero_ne_one, Function.update_self,
      Function.update_of_ne Fin.zero_ne_one, Function.update_self, Fintype.card_fin] at h01
    change (H i).addDiffCount
      (Finset.univ.biUnion fun r : Fin (ch j) ↦ Hb.image (((r.1 : ℕ) : ZMod n) + ·)) g =
      #(H i) * (ch j * #Hb) / n at h01
    rwa [hHj_eq] at h01
  have hgcd_either : ∀ ⦃i j : Fin m⦄, i ≠ j →
      Nat.gcd (a i) (a j) ∣ ch i ∨ Nat.gcd (a i) (a j) ∣ ch j := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · cases hc : choice i j hlt
      · right; exact (chunkAlg_gcd_dvd choice a hlt).2 hc
      · left; exact (chunkAlg_gcd_dvd choice a hlt).1 hc
    · exact absurd heq hij
    · cases hc : choice j i hgt
      · left; rw [Nat.gcd_comm]; exact (chunkAlg_gcd_dvd choice a hgt).2 hc
      · right; rw [Nat.gcd_comm]; exact (chunkAlg_gcd_dvd choice a hgt).1 hc
  have hdiff : ∀ ⦃i j : Fin m⦄, i ≠ j →
      ∃ lam : ℕ, ∀ g : ZMod n, Finset.addDiffCount (H i) (H j) g = lam := fun i j hij ↦ by
    rcases hgcd_either hij with hi | hj
    · exact hpair_of i j hi
    · obtain ⟨lam, hlam⟩ := hpair_of j i (Nat.gcd_comm (a i) (a j) ▸ hj)
      exact ⟨lam, fun g ↦ by rw [← neg_neg g, Finset.addDiffCount_neg_comm, hlam (-g)]⟩
  have hinj_sub : Function.Injective (fun i : Fin m ↦ AddSubgroup.zmultiples (a i : ZMod n)) :=
    fun i j hij ↦ ha_inj <| by
      dsimp only at hij
      have hcard_eq : n / a i = n / a j := by
        rw [← card_zmultiples_of_dvd (ha_dvd i), ← card_zmultiples_of_dvd (ha_dvd j), hij]
      have hna_pos : 0 < n / a i := Nat.div_pos (Nat.le_of_dvd hn (ha_dvd i)) (ha_pos i)
      have hmul : (n / a i) * a i = (n / a i) * a j := by
        rw [Nat.div_mul_cancel (ha_dvd i), hcard_eq, Nat.div_mul_cancel (ha_dvd j)]
      exact Nat.eq_of_mul_eq_mul_left hna_pos hmul
  refine ⟨IsNonDisjointGPSEDF.of_const (ZMod.card n) (Fintype.card_fin m) hcard hdiff, ?_,
    hinj_sub⟩
  intro i j hij
  rw [Finset.gpsedfLambdaMatrix_offDiag _ _ hij]
  have hdvd_ch : Nat.gcd (a i) (a j) ∣ ch i * ch j := by
    rcases hgcd_either hij with hi | hj
    · exact dvd_mul_of_dvd_left hi _
    · exact dvd_mul_of_dvd_right hj _
  have hdvd_prod : a i * a j ∣ n * ch i * ch j := by
    rw [← Nat.gcd_mul_lcm (a i) (a j)]
    have h := mul_dvd_mul hdvd_ch (Nat.lcm_dvd (ha_dvd i) (ha_dvd j))
    simpa [mul_comm (ch i * ch j) n, mul_assoc] using h
  have hmul_eq : ((n / a i) * ch i * ((n / a j) * ch j)) * (a i * a j) =
      (n * ((n * ch i * ch j) / (a i * a j))) * (a i * a j) := by
    rw [mul_assoc n, Nat.div_mul_cancel hdvd_prod]
    calc ((n / a i) * ch i * ((n / a j) * ch j)) * (a i * a j)
        = ((n / a i) * a i) * ((n / a j) * a j) * (ch i * ch j) := by ring
      _ = n * n * (ch i * ch j) := by
          rw [Nat.div_mul_cancel (ha_dvd i), Nat.div_mul_cancel (ha_dvd j)]
      _ = n * (n * ch i * ch j) := by ring
  have hmul_cancel := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (ha_pos i) (ha_pos j)) hmul_eq
  rw [hmul_cancel, Nat.mul_div_right _ hn]

/-! ### Three-Set Construction, Example, and Subgroup Partitions (`thm:3sets`, `ex:3sets`) -/

/-- Corollary (`\label{thm:3sets}`, `main.tex:768-775`): for `1 ≤ n` and distinct divisors
`a : Fin 3 → ℕ` of `n`, `H i = ⋃_{r < gcd(a i, a (i + 1))} (r + a_i ℤ_n)` is a non-disjoint
`(n, 3; fun i ↦ (n / a i) * gcd(a i, a (i + 1)))`-GPSEDF in `ZMod n` with
`λ_{i, i+1} = λ_{i+1, i} = (n * gcd(a (i + 1), a (i + 2))) / lcm(a i, a (i + 1))`. -/
theorem cor_3sets {n : ℕ} (hn : 1 ≤ n) (a : Fin 3 → ℕ) (ha_inj : Function.Injective a)
    (ha_dvd : ∀ i : Fin 3, a i ∣ n) :
    let _ : NeZero n := ⟨by omega⟩
    let k : Fin 3 → ℕ := fun i ↦ (n / a i) * Nat.gcd (a i) (a (i + 1))
    let H : Fin 3 → Finset (ZMod n) := fun i ↦
      (Finset.range (Nat.gcd (a i) (a (i + 1)))).biUnion fun r : ℕ ↦
        (Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a i : ZMod n))).image
          (((r : ℕ) : ZMod n) + ·)
    IsNonDisjointGPSEDF n 3 k H ∧
      ∀ i : Fin 3,
        Finset.gpsedfLambdaMatrix n k i (i + 1) =
          (n * Nat.gcd (a (i + 1)) (a (i + 2))) / Nat.lcm (a i) (a (i + 1)) ∧
        Finset.gpsedfLambdaMatrix n k (i + 1) i =
          Finset.gpsedfLambdaMatrix n k i (i + 1) := by
  intro _ k H
  let choice : ∀ i j : Fin 3, i < j → Bool := fun i j _ ↦ !(i.1 == 0 && j.1 == 2)
  have hfr : List.finRange 3 = [0, 1, 2] := rfl
  have hc01 : ∀ h, choice 0 1 h = true := fun _ ↦ rfl
  have hc02 : ∀ h, choice 0 2 h = false := fun _ ↦ rfl
  have hc12 : ∀ h, choice 1 2 h = true := fun _ ↦ rfl
  have hch : chunkAlg choice a = fun i ↦ Nat.gcd (a i) (a (i + 1)) := by
    dsimp only [chunkAlg, chunkAlgRow]
    rw [hfr]
    dsimp only [List.foldl, chunkAlgStep]
    simp only [show ¬ (0 : Fin 3) < 0 by decide, show (0 : Fin 3) < 1 by decide,
      show (0 : Fin 3) < 2 by decide, show ¬ (1 : Fin 3) < 0 by decide,
      show ¬ (1 : Fin 3) < 1 by decide, show (1 : Fin 3) < 2 by decide,
      show ¬ (2 : Fin 3) < 0 by decide, show ¬ (2 : Fin 3) < 1 by decide,
      show ¬ (2 : Fin 3) < 2 by decide, ↓reduceDIte, hc01, hc02, hc12]
    ext i; fin_cases i <;> simp [Nat.lcm_one_left, Nat.gcd_comm]
  have halg := thm_AlgGps hn a ha_inj ha_dvd choice
  rw [hch] at halg
  refine ⟨halg.1, fun i ↦ ?_⟩
  have hne : i ≠ i + 1 := by fin_cases i <;> decide
  refine ⟨?_, by rw [Finset.gpsedfLambdaMatrix_offDiag _ _ hne.symm,
    Finset.gpsedfLambdaMatrix_offDiag _ _ hne, mul_comm]⟩
  rw [halg.2.1 hne]
  have hgcd_pos := Nat.gcd_pos_of_pos_left (a (i + 1)) (Nat.pos_of_dvd_of_pos (ha_dvd i) hn)
  have hnum : n * Nat.gcd (a i) (a (i + 1)) * Nat.gcd (a (i + 1)) (a (i + 1 + 1)) =
      Nat.gcd (a i) (a (i + 1)) * (n * Nat.gcd (a (i + 1)) (a (i + 2))) := by
    rw [add_assoc]; norm_num; ring
  rw [hnum, (Nat.gcd_mul_lcm (a i) (a (i + 1))).symm, Nat.mul_div_mul_left _ _ hgcd_pos]

/-- Example (`\label{ex:3sets}`, `main.tex:777-786`): in `ZMod 24` with `a = ![4, 6, 8]`,
`cor_3sets` produces the non-disjoint `(24, 3; 12, 8, 12)`-GPSEDF with `λ_{1,2} = 4`,
`λ_{2,3} = 4`, `λ_{3,1} = 6` and the corresponding binary sequences of lengths `24`. -/
theorem example_3sets :
    let S0 : Finset (ZMod 24) := {0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21}
    let S1 : Finset (ZMod 24) := {0, 1, 6, 7, 12, 13, 18, 19}
    let S2 : Finset (ZMod 24) := {0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19}
    let F : Fin 3 → Finset (ZMod 24) := ![S0, S1, S2]
    IsNonDisjointGPSEDF 24 3 ![12, 8, 12] F ∧
      Finset.gpsedfLambdaMatrix 24 ![12, 8, 12] = !![0, 4, 6; 4, 0, 4; 6, 4, 0] ∧
      (∀ t : Fin 24, seqOfFinset S0 (t.1 : ZMod 24) = if t.1 % 4 < 2 then 1 else 0) ∧
      (∀ t : Fin 24, seqOfFinset S1 (t.1 : ZMod 24) = if t.1 % 6 < 2 then 1 else 0) ∧
      (∀ t : Fin 24, seqOfFinset S2 (t.1 : ZMod 24) = if t.1 % 8 < 4 then 1 else 0) ∧
      (∀ ⦃i j : Fin 3⦄, i ≠ j → ∀ δ : ZMod 24,
        seqCrossCorr (seqOfFinset (F i)) (seqOfFinset (F j)) δ =
          !![0, 4, 6; 4, 0, 4; 6, 4, 0] i j) := by
  intro S0 S1 S2 F
  let a : Fin 3 → ℕ := ![4, 6, 8]
  have hcor := (cor_3sets (by decide : 1 ≤ 24) a
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [a])
    (fun i ↦ by fin_cases i <;> decide)).1
  have hk_eq : (fun i : Fin 3 ↦ (24 / a i) * Nat.gcd (a i) (a (i + 1))) = ![12, 8, 12] := by
    ext i; fin_cases i <;> decide
  have hF_eq : (fun i : Fin 3 ↦
      (Finset.range (Nat.gcd (a i) (a (i + 1)))).biUnion fun r : ℕ ↦
        (Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a i : ZMod 24))).image
          (((r : ℕ) : ZMod 24) + ·)) = F := by
    have hfilt : ∀ i : Fin 3,
        Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a i : ZMod 24)) =
          Finset.univ.filter fun x : ZMod 24 ↦ a i ∣ x.val := fun i ↦ by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_zmultiples_natCast_iff_dvd (by fin_cases i <;> decide : a i ∣ 24) x
    funext i; fin_cases i <;> rw [hfilt] <;> decide
  rw [hk_eq, hF_eq] at hcor
  have hmat : Finset.gpsedfLambdaMatrix 24 ![12, 8, 12] = !![0, 4, 6; 4, 0, 4; 6, 4, 0] := by
    ext i j; simp only [Finset.gpsedfLambdaMatrix_apply]; fin_cases i <;> fin_cases j <;> decide
  refine ⟨hcor, hmat, by simp only [seqOfFinset_apply]; decide,
    by simp only [seqOfFinset_apply]; decide, by simp only [seqOfFinset_apply]; decide,
    fun i j hij δ ↦ ?_⟩
  rw [seqCrossCorr_seqOfFinset, (isNonDisjointGPSEDF_iff.mp hcor).2.2.2 hij.symm δ]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Theorem (`main.tex:792-801`): if `H : ι → Subgroup G` is a partition of a finite group `G` by
nontrivial subgroups (`∀ i, H i ≠ ⊥`, `∀ g ≠ 1, ∃! i, g ∈ H i`) with `|G| = |H i| |H j|` for all
`i ≠ j` and `2 ≤ m`, then automatically `3 ≤ m` and:
`(i)` `F i = (H i : Set G).toFinset` is a non-disjoint GPSEDF with `λ_{i,j} = 1` (and a non-disjoint
PSEDF when all `|H i|` are equal);
`(ii)` `H' i = (H i : Set G).toFinset.erase 1` is a classical GEDF (and classical EDF when all
`|H i|` are equal), and is never a classical GSEDF (nor classical SEDF when equal). -/
theorem thm_subgroup_partition_gedf {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hm : Fintype.card ι = m) (hm2 : 2 ≤ m)
    (H : ι → Subgroup G) [∀ i, DecidablePred (· ∈ H i)]
    (hH_ne_bot : ∀ i : ι, H i ≠ ⊥)
    (hpart : ∀ g : G, g ≠ 1 → ∃! i : ι, g ∈ H i)
    (hcard_mul : ∀ ⦃i j : ι⦄, i ≠ j → Nat.card G = Nat.card (H i) * Nat.card (H j)) :
    let F : ι → Finset G := fun i ↦ (H i : Set G).toFinset
    let H' : ι → Finset G := fun i ↦ (H i : Set G).toFinset.erase 1
    3 ≤ m ∧
      (IsMulNonDisjointGPSEDF (Fintype.card G) m (fun i ↦ Nat.card (H i)) F ∧
        (∀ ⦃i j : ι⦄, i ≠ j →
          Finset.gpsedfLambdaMatrix (Fintype.card G) (fun i ↦ Nat.card (H i)) i j = 1) ∧
        (∀ k : ℕ, (∀ i : ι, Nat.card (H i) = k) →
          IsMulNonDisjointPSEDF (Fintype.card G) m k 1 F)) ∧
      (IsMulGeneralizedEDF (Fintype.card G) m (fun i ↦ Nat.card (H i) - 1)
          ((m - 1) * (m - 2)) H' ∧
        (¬ ∃ lam : ι → ℕ,
          IsMulGeneralizedStrongEDF (Fintype.card G) m (fun i ↦ Nat.card (H i) - 1) lam H') ∧
        (∀ k : ℕ, (∀ i : ι, Nat.card (H i) = k) →
          IsMulExternalDifferenceFamily (Fintype.card G) m (k - 1) ((m - 1) * (m - 2)) H' ∧
            ¬ ∃ lam : ℕ, IsMulStrongEDF (Fintype.card G) m (k - 1) lam H')) := by
  intro F H'
  have hex_ne_one : ∀ i : ι, ∃ g : G, g ∈ H i ∧ g ≠ 1 := fun i ↦ by
    by_contra h; apply hH_ne_bot i; rw [Subgroup.eq_bot_iff_forall]
    intro g hg; by_contra hg1; exact h ⟨g, hg, hg1⟩
  have hH_inj : Function.Injective H := fun i j hij ↦
    let ⟨g, hg, hg1⟩ := hex_ne_one i; (hpart g hg1).unique hg (hij ▸ hg)
  have hH_inf_bot : ∀ ⦃i j : ι⦄, i ≠ j → H i ⊓ H j = ⊥ := fun i j hij ↦ by
    rw [Subgroup.eq_bot_iff_forall]; intro g hg; by_contra hg1
    exact hij ((hpart g hg1).unique hg.1 hg.2)
  have hmul_univ : ∀ ⦃i j : ι⦄, i ≠ j → (H i : Set G) * (H j : Set G) = Set.univ := fun i j hij ↦ by
    have hgt := lem_group_theory (H i) (H j)
    have hcard_prod : Nat.card ↥((H i : Set G) * (H j : Set G)) = Nat.card G := by
      have hmul := hgt.2.2.1.1
      rwa [hH_inf_bot hij, Subgroup.card_bot, mul_one, ← hcard_mul hij] at hmul
    exact hgt.2.2.2.1.mpr hcard_prod
  have hthmi := thm_groups_i hm H hH_inj hmul_univ
  have hgp := hthmi.1
  rw [isMulNonDisjointGPSEDF_iff] at hgp
  have hlam : ∀ ⦃i j : ι⦄, i ≠ j →
      Finset.gpsedfLambdaMatrix (Fintype.card G) (fun i ↦ Nat.card (H i)) i j = 1 :=
    fun i j hij ↦ by rw [hthmi.2.1 hij, hH_inf_bot hij, Subgroup.card_bot]
  have hpse : ∀ k : ℕ, (∀ i : ι, Nat.card (H i) = k) →
      IsMulNonDisjointPSEDF (Fintype.card G) m k 1 F := fun k hk ↦ by
    rw [isMulNonDisjointPSEDF_iff]
    refine ⟨hgp.1, hgp.2.1, fun i ↦ (hgp.2.2.1 i).trans (hk i), fun i j hij g ↦ ?_⟩
    have h1 := hlam hij; rw [Finset.gpsedfLambdaMatrix_offDiag _ _ hij] at h1
    exact (hgp.2.2.2 hij g).trans h1
  have hH'_disj : Pairwise fun i j ↦ Disjoint (H' i) (H' j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun g hgi hgj ↦ by
      simp only [H', Finset.mem_erase, Set.mem_toFinset, SetLike.mem_coe] at hgi hgj
      exact hij ((hpart g hgi.1).unique hgi.2 hgj.2)
  have hF_one : ∀ i : ι, (1 : G) ∈ F i := fun i ↦ Set.mem_toFinset.mpr (H i).one_mem
  have hH'_card : ∀ i : ι, #(H' i) = Nat.card (H i) - 1 := fun i ↦ by
    rw [Finset.card_erase_of_mem (hF_one i), hgp.2.2.1 i]
  have hm3 : 3 ≤ m := by
    by_contra hm_lt
    have hm_eq : Fintype.card ι = 2 := by omega
    let e := Fintype.equivFinOfCardEq hm_eq; let i := e.symm 0; let j := e.symm 1
    have hij : i ≠ j := e.symm.injective.ne (by decide)
    have hbi : (Finset.univ : Finset G).erase 1 = (Finset.univ : Finset ι).biUnion H' := by
      ext g; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, true_and,
        H', Set.mem_toFinset, SetLike.mem_coe]
      exact ⟨fun hg1 ↦ let ⟨r, hr, _⟩ := hpart g hg1; ⟨r, hg1, hr⟩, fun ⟨_, hg1, _⟩ ↦ hg1⟩
    have huniv_fin : (Finset.univ : Finset ι) = {i, j} := by
      ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases finTwo_eq (e r) with h | h <;> [left; right] <;> exact e.injective (by simp [i, j, h])
    have hsum_G : Fintype.card G - 1 = (Nat.card (H i) - 1) + (Nat.card (H j) - 1) := by
      rw [← Finset.card_univ (α := G), ← Finset.card_erase_of_mem (Finset.mem_univ (1 : G)), hbi,
        Finset.card_biUnion (fun a _ b _ hab ↦ hH'_disj hab), huniv_fin, Finset.sum_pair hij,
        hH'_card i, hH'_card j]
    have hG_mul : Fintype.card G = Nat.card (H i) * Nat.card (H j) := by
      rw [← Nat.card_eq_fintype_card]; exact hcard_mul hij
    have hge2 : ∀ r : ι, 2 ≤ Nat.card (H r) := fun r ↦ by
      obtain ⟨g, hg, hg1⟩ := hex_ne_one r
      have hpos : 0 < #(H' r) :=
        Finset.card_pos.mpr ⟨g, Finset.mem_erase.mpr ⟨hg1, Set.mem_toFinset.mpr hg⟩⟩
      have hcr := hH'_card r; omega
    have hi2 := hge2 i; have hj2 := hge2 j
    have := Nat.mul_le_mul_left (Nat.card (H i)) hj2
    have := Nat.mul_le_mul_right (Nat.card (H j)) hi2; omega
  have hval : ∀ i : ι, (F i).val = (1 : G) ::ₘ (H' i).val := fun i ↦ by
    rw [← Finset.insert_erase (hF_one i), Finset.insert_val_of_notMem (Finset.notMem_erase 1 _)]
  have hleft_one : ∀ (i : ι) (g : G), g ≠ 1 →
      Multiset.mulDiffCount ({1} : Multiset G) (H' i).val g = if g ∈ H' i then 1 else 0 := by
    intro i g hg1
    rw [← Finset.singleton_val, ← Finset.mulDiffCount_eq_multiset_mulDiffCount,
      Finset.mulDiffCount_eq_card_filter_div]
    have hinv_mem : g⁻¹ ∈ H' i ↔ g ∈ H' i := by
      simp only [H', Finset.mem_erase, Set.mem_toFinset, SetLike.mem_coe, inv_ne_one,
        Subgroup.inv_mem_iff]
    have hfilt : (({1} : Finset G) ×ˢ H' i).filter (fun p ↦ p.1 / p.2 = g) =
        if g ∈ H' i then {(1, g⁻¹)} else ∅ := by
      ext ⟨a, b⟩; split_ifs with hgH
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.ext_iff]
        constructor
        · rintro ⟨⟨ha, _⟩, hab⟩; subst ha; rw [one_div] at hab
          exact ⟨rfl, inv_eq_iff_eq_inv.mp hab⟩
        · rintro ⟨ha, hb⟩; subst ha hb
          exact ⟨⟨rfl, hinv_mem.mpr hgH⟩, (div_inv_eq_mul 1 g).trans (one_mul g)⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro ⟨ha, hb⟩ hab; subst ha; rw [one_div] at hab
        exact hgH (hinv_mem.mp ((inv_eq_iff_eq_inv.mp hab) ▸ hb))
    rw [hfilt]; split_ifs <;> simp
  have hdiff_H' : ∀ ⦃i j : ι⦄, i ≠ j → ∀ g : G, g ≠ 1 →
      Finset.mulDiffCount (H' i) (H' j) g = if g ∈ H' i ∨ g ∈ H' j then 0 else 1 := by
    intro i j hij g hg1
    have hF1 : Finset.mulDiffCount (F i) (F j) g = 1 := by
      have h1 := hlam hij; rw [Finset.gpsedfLambdaMatrix_offDiag _ _ hij] at h1
      exact (hgp.2.2.2 hij g).trans h1
    have hright : Multiset.mulDiffCount (H' i).val ({1} : Multiset G) g =
        if g ∈ H' i then 1 else 0 := by
      rw [← Multiset.mulDiffCount_inv_comm, hleft_one i g⁻¹ (inv_ne_one.mpr hg1)]
      simp only [H', Finset.mem_erase, Set.mem_toFinset, SetLike.mem_coe, inv_ne_one,
        Subgroup.inv_mem_iff]
    rw [Finset.mulDiffCount_eq_multiset_mulDiffCount, hval i, hval j,
      Multiset.mulDiffCount_cons_left, Multiset.mulDiffCount_cons_right,
      Multiset.mulDiffCount_cons_right, Multiset.mulDiffCount_singleton,
      hleft_one j g hg1, hright, ← Finset.mulDiffCount_eq_multiset_mulDiffCount] at hF1
    have h11 : (if (1 : G) * 1⁻¹ = g then 1 else 0) = 0 := by simp [hg1.symm]
    rw [h11, zero_add] at hF1
    by_cases hgi : g ∈ H' i <;> by_cases hgj : g ∈ H' j
    · exact (Finset.disjoint_left.mp (hH'_disj hij) hgi hgj).elim
    all_goals simp only [hgi, hgj, true_or, or_true, or_self, ↓reduceIte] at hF1 ⊢; omega
  have hrow_sum : ∀ (i r₀ : ι) (g : G), g ≠ 1 → g ∈ H' r₀ →
      ∑ j ∈ (Finset.univ : Finset ι).erase i, Finset.mulDiffCount (H' i) (H' j) g =
        if i = r₀ then 0 else m - 2 := by
    intro i r₀ g hg1 hgr₀
    have hterm : ∀ j ∈ (Finset.univ : Finset ι).erase i,
        Finset.mulDiffCount (H' i) (H' j) g = if i = r₀ ∨ j = r₀ then 0 else 1 := fun j hj ↦ by
      rw [hdiff_H' (Finset.mem_erase.mp hj).1.symm g hg1]
      have hiff : ∀ k : ι, g ∈ H' k ↔ k = r₀ := fun k ↦
        ⟨fun h ↦ by by_contra hne; exact Finset.disjoint_left.mp (hH'_disj hne) h hgr₀,
          fun h ↦ h ▸ hgr₀⟩
      simp only [hiff]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hir₀
    · simp [hir₀]
    · have hr₀_mem : r₀ ∈ (Finset.univ : Finset ι).erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hir₀, Finset.mem_univ r₀⟩
      rw [← Finset.add_sum_erase _ _ hr₀_mem]
      simp only [or_true, ↓reduceIte, zero_add]
      have h1 : ∀ j ∈ ((Finset.univ : Finset ι).erase i).erase r₀,
          (if i = r₀ ∨ j = r₀ then 0 else 1) = 1 := fun j hj ↦ by
        simp [hir₀, (Finset.mem_erase.mp hj).1]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hr₀_mem,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hm, smul_eq_mul, mul_one]
      omega
  have hgedf : IsMulGeneralizedEDF (Fintype.card G) m (fun i ↦ Nat.card (H i) - 1)
      ((m - 1) * (m - 2)) H' := by
    rw [isMulGeneralizedEDF_iff]
    refine ⟨rfl, hm, hH'_card, hH'_disj, fun g hg1 ↦ ?_⟩
    obtain ⟨r₀, hr₀, _⟩ := hpart g hg1
    have hgr₀ : g ∈ H' r₀ := Finset.mem_erase.mpr ⟨hg1, Set.mem_toFinset.mpr hr₀⟩
    rw [Finset.sum_congr rfl fun i _ ↦ hrow_sum i r₀ g hg1 hgr₀,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
    simp only [↓reduceIte, zero_add]
    have hconst : ∀ i ∈ (Finset.univ : Finset ι).erase r₀, (if i = r₀ then 0 else m - 2) = m - 2 :=
      fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, hm, smul_eq_mul]
  have hnot_gsedf : ¬ ∃ lam : ι → ℕ,
      IsMulGeneralizedStrongEDF (Fintype.card G) m (fun i ↦ Nat.card (H i) - 1) lam H' := by
    rintro ⟨lam, hlam_g⟩; rw [isMulGeneralizedStrongEDF_iff] at hlam_g
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    obtain ⟨g, hg, hg1⟩ := hex_ne_one i
    have hgi : g ∈ H' i := Finset.mem_erase.mpr ⟨hg1, Set.mem_toFinset.mpr hg⟩
    have hlam0 := (hlam_g.2.2.2.2 i g hg1).symm.trans (hrow_sum i i g hg1 hgi)
    simp only [↓reduceIte] at hlam0
    have hcard_er : 1 ≤ #((Finset.univ : Finset ι).erase i) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hm]; omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hcard_er
    obtain ⟨g', hg', hg'1⟩ := hex_ne_one j₀
    have hg'j₀ : g' ∈ H' j₀ := Finset.mem_erase.mpr ⟨hg'1, Set.mem_toFinset.mpr hg'⟩
    have hlam_pos := (hlam_g.2.2.2.2 i g' hg'1).symm.trans (hrow_sum i j₀ g' hg'1 hg'j₀)
    have hij₀ : i ≠ j₀ := (Finset.mem_erase.mp hj₀).1.symm
    simp only [hij₀, ↓reduceIte] at hlam_pos; omega
  refine ⟨hm3, ⟨hthmi.1, hlam, hpse⟩, hgedf, hnot_gsedf, fun k hk ↦ ?_⟩
  have hedf : IsMulExternalDifferenceFamily (Fintype.card G) m (k - 1) ((m - 1) * (m - 2)) H' := by
    rw [isMulExternalDifferenceFamily_iff]; rw [isMulGeneralizedEDF_iff] at hgedf
    exact ⟨hgedf.1, hgedf.2.1, fun i ↦ (hgedf.2.2.1 i).trans (by rw [hk i]), hgedf.2.2.2.1,
      hgedf.2.2.2.2⟩
  refine ⟨hedf, fun ⟨lam, hsedf⟩ ↦ hnot_gsedf ⟨fun _ ↦ lam, ?_⟩⟩
  have hgs := hsedf.isMulGeneralizedStrongEDF; rw [isMulGeneralizedStrongEDF_iff] at hgs ⊢
  exact ⟨hgs.1, hgs.2.1, fun i ↦ (hgs.2.2.1 i).trans (by rw [hk i]), hgs.2.2.2.1, hgs.2.2.2.2⟩

end

end Papers.arxiv_2403_16284
