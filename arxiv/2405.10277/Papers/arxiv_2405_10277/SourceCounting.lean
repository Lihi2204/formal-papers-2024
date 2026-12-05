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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Counting Structured Sources, Polynomial Maps, and `AC[⊕]` Circuits

Formalizes Propositions 2.6 (`prop:countingSources`) and 2.7 (`prop:countPolys`) of Golovnev, Guo,
Hatami, Nagargoje, and Yan, *Hilbert Functions and Low-Degree Randomness Extractors*
(`arXiv:2405.10277`):

* `card_localSources_le`: at most `2^{2^d n + 2 d n log₂ n}` `d`-local sources on `𝔽_2^n`.
* `card_decisionForestSources_le`: at most `2^{(d + log₂ n) 2^{d+1} n}` depth-`d` decision forest
  sources on `𝔽_2^n`.
* `card_degreeMaps_le`: at most `2^{n \binom{m}{\le d}}` degree-`d` maps `𝔽_2^m → 𝔽_2^n`.
* `card_acPlusCircuitMaps_le` / `card_acPlusCircuitMaps_pow_le`: at most `2^{4 s (s + m)}` maps
  `𝔽_2^m → 𝔽_2^n` computed by size-`≤ s` `AC[⊕]` circuits (`s ≥ n ≥ 1, m ≥ 1`).
-/

public section

namespace Papers.arxiv_2405_10277

open Finset
open scoped Cslib.Probability.PMF

/-! ### Uniform Pushforward Under Variable Restriction -/

section UniformRestrict

private theorem ncard_range_le_card {α β : Type*} [Fintype α] (f : α → β) :
    (Set.range f).ncard ≤ Fintype.card α := by
  classical
  have h : Set.range f = ((Finset.univ.image f : Finset β) : Set β) := by ext y; simp
  rw [h, Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp)

/-- If `f : (Fin m → ZMod 2) → α` depends only on coordinates in `R : Finset (Fin m)` and
`e : R ↪ Fin m'` embeds `R` into `Fin m'`, then `f(U_m) = g(U_{m'})` where `g` reads `R` via `e`. -/
private theorem uniform_map_eq_of_dependsOn {m m' : ℕ} {α : Type*}
    (f : (Fin m → ZMod 2) → α) (R : Finset (Fin m))
    (hdep : ∀ x y : Fin m → ZMod 2, (∀ i ∈ R, x i = y i) → f x = f y)
    (e : R ↪ Fin m') :
    let g : (Fin m' → ZMod 2) → α := fun z =>
      f (fun i => if hi : i ∈ R then z (e ⟨i, hi⟩) else 0)
    (Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2)).map f =
      (Cslib.Probability.PMF.uniformOfFintype (Fin m' → ZMod 2)).map g := by
  classical
  intro g
  let h : (R → ZMod 2) → α := fun w => f (fun i => if hi : i ∈ R then w ⟨i, hi⟩ else 0)
  have hf_factor : f = h ∘ fun (x : Fin m → ZMod 2) (i : R) => x i.1 := by
    funext x
    exact hdep x _ fun i hi => by simp [hi]
  have hg_factor : g = h ∘ fun (z : Fin m' → ZMod 2) (i : R) => z (e i) := rfl
  have hproj_unif : ∀ {k : ℕ} (ι : R ↪ Fin k),
      (Cslib.Probability.PMF.uniformOfFintype (Fin k → ZMod 2)).map (fun x i => x (ι i)) =
        Cslib.Probability.PMF.uniformOfFintype (R → ZMod 2) := by
    intro k ι
    ext w
    rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.uniformOfFintype_apply]
    simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, eq_comm (a := w)]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    let img : Finset (Fin k) := Finset.univ.image ι
    have himg_card : img.card = R.card := by
      rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_coe]
    have hfiber : (Finset.univ.filter fun x : Fin k → ZMod 2 => (fun i : R => x (ι i)) = w).card =
        2 ^ (k - R.card) := by
      let comp : Finset (Fin k) := Finset.univ \ img
      have hcomp_card : comp.card = k - R.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          himg_card]
      have hcard_fun : Fintype.card (comp → ZMod 2) = 2 ^ (k - R.card) := by
        rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, hcomp_card]
      rw [← hcard_fun]
      refine (Finset.card_bij (fun x _ (j : comp) => x j.1) ?_ ?_ ?_).trans Finset.card_univ
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        ext c
        by_cases hc : c ∈ img
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
          exact (congrFun h1 i).trans (congrFun h2 i).symm
        · have hcc : c ∈ comp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩
          exact congrFun heq ⟨c, hcc⟩
      · intro u _
        let x : Fin k → ZMod 2 := fun c =>
          if hc : c ∈ img then
            w (Finset.mem_image.mp hc).choose
          else
            u ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩⟩
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i => ?_⟩,
          funext fun j => ?_⟩
        · have hi : ι i ∈ img := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          simp only [x, hi, ↓reduceDIte]
          have hch := (Finset.mem_image.mp hi).choose_spec.2
          rw [ι.injective hch]
        · have hj : j.1 ∉ img := (Finset.mem_sdiff.mp j.2).2
          simp [x, hj]
    have hR_le_k : R.card ≤ k := by
      rw [← himg_card]
      exact (Finset.card_le_univ img).trans_eq (Fintype.card_fin k)
    rw [hfiber, Nat.cast_pow, Nat.cast_ofNat]
    have hk_eq : (Fintype.card (Fin k → ZMod 2) : ENNReal) =
        (2 ^ (k - R.card) : ENNReal) * (Fintype.card (R → ZMod 2) : ENNReal) := by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_coe,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [← pow_add, Nat.sub_add_cancel hR_le_k]
    have hne0 : (2 ^ (k - R.card) : ENNReal) ≠ 0 := by simp
    have hnetop : (2 ^ (k - R.card) : ENNReal) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
    rw [hk_eq, ENNReal.mul_inv (Or.inl hne0) (Or.inl hnetop), ← mul_assoc,
      ENNReal.mul_inv_cancel hne0 hnetop, one_mul]
  have hsub_eq : (fun (x : Fin m → ZMod 2) (i : R) => x i.1) =
      fun x i => x (Function.Embedding.subtype (· ∈ R) i) := rfl
  rw [hf_factor, hg_factor, ← PMF.map_comp, ← PMF.map_comp, hsub_eq,
    hproj_unif (Function.Embedding.subtype _), hproj_unif e]

end UniformRestrict

/-! ### Proposition 2.6: Counting Local and Decision Forest Sources (`prop:countingSources`) -/

section CountingSources

/-- Elementary binomial bound `Nat.choose (d * n) d ≤ n ^ (2 * d)` for all `n ≥ 1, d ≥ 0`. -/
theorem choose_mul_le_pow_two_mul {n d : ℕ} (hn : 1 ≤ n) :
    Nat.choose (d * n) d ≤ n ^ (2 * d) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hm_pos : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hterm : (Nat.choose (d * n) d : ℝ) * (1 / ((n - 1 : ℕ) : ℝ)) ^ d ≤
        (1 + 1 / ((n - 1 : ℕ) : ℝ)) ^ (d * n) := by
      rw [add_comm, add_pow]
      have hmem : d ∈ Finset.range (d * n + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_mul_of_pos_right d hn))
      have hsingle := Finset.single_le_sum (f := fun i =>
        (1 / ((n - 1 : ℕ) : ℝ)) ^ i * (1 : ℝ) ^ (d * n - i) * (Nat.choose (d * n) i : ℝ))
        (fun i _ => by positivity) hmem
      simpa [mul_comm] using hsingle
    have h1plus : 1 + 1 / ((n - 1 : ℕ) : ℝ) = (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
      field_simp [hm_pos.ne']
      linarith
    have hpow_le_n : ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) ≤ (n : ℝ) := by
      rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn3
      · norm_num
      · have hle_exp : (1 + 1 / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) ≤ Real.exp 1 := by
          calc (1 + 1 / ((n - 1 : ℕ) : ℝ)) ^ (n - 1)
              ≤ (Real.exp (1 / ((n - 1 : ℕ) : ℝ))) ^ (n - 1) := by
                gcongr
                linarith [Real.add_one_le_exp (1 / ((n - 1 : ℕ) : ℝ))]
            _ = Real.exp ((n - 1 : ℕ) * (1 / ((n - 1 : ℕ) : ℝ))) := by
                rw [← Real.exp_nat_mul]
            _ = Real.exp 1 := by
                congr 1; field_simp [hm_pos.ne']
        rw [← h1plus]
        have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        linarith
    have hrhs : (1 + 1 / ((n - 1 : ℕ) : ℝ)) ^ (d * n) ≤
        ((n : ℝ) ^ (2 * d)) * (1 / ((n - 1 : ℕ) : ℝ)) ^ d := by
      rw [h1plus, mul_comm d n, pow_mul]
      have hbase : ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ n =
          (n : ℝ) * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) * (1 / ((n - 1 : ℕ) : ℝ)) := by
        have hpow : ∀ x : ℝ, x ^ n = x ^ (n - 1) * x := fun x => by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
        rw [hpow]
        ring
      rw [hbase, mul_pow, mul_pow]
      have hpow_d : (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1)) ^ d ≤ (n : ℝ) ^ d :=
        pow_le_pow_left₀ (by positivity) hpow_le_n d
      have hmul : (n : ℝ) ^ d * (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1)) ^ d ≤
          (n : ℝ) ^ (2 * d) := by
        calc (n : ℝ) ^ d * (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1)) ^ d
            ≤ (n : ℝ) ^ d * (n : ℝ) ^ d := mul_le_mul_of_nonneg_left hpow_d (by positivity)
          _ = (n : ℝ) ^ (2 * d) := by rw [← pow_add, two_mul]
      exact mul_le_mul_of_nonneg_right hmul (by positivity)
    have hreal : (Nat.choose (d * n) d : ℝ) ≤ (n : ℝ) ^ (2 * d) :=
      le_of_mul_le_mul_right (hterm.trans hrhs) (by positivity)
    exact_mod_cast hreal

/-- **Proposition 2.6(a) (`prop:countingSources`)**: for `n ≥ 1`, the set of `d`-local sources
over `𝔽_2^n` is finite and has cardinality at most `2^{2^d n + 2 d n log₂ n}`. -/
theorem card_localSources_le {n d : ℕ} (hn : 1 ≤ n) :
    ({X : PMF (Fin n → ZMod 2) | IsLocalSource n d X}).Finite ∧
    (({X : PMF (Fin n → ZMod 2) | IsLocalSource n d X}).ncard : ℝ) ≤
      (2 : ℝ) ^ ((2 ^ d * n : ℝ) + 2 * d * n * Real.logb 2 n) := by
  classical
  -- Canonical encoding: each output `j : Fin n` specifies a `d`-subset of `Fin (d * n)` and a
  -- truth table on `Fin d → ZMod 2`.
  let Code := Fin n → {T : Finset (Fin (d * n)) // T.card = d} × ((Fin d → ZMod 2) → ZMod 2)
  let decode : Code → PMF (Fin n → ZMod 2) := fun c =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin (d * n) → ZMod 2)).map fun z j =>
      (c j).2 (fun t => z ((c j).1.1.orderIsoOfFin (c j).1.2 t))
  have hsub : {X : PMF (Fin n → ZMod 2) | IsLocalSource n d X} ⊆ Set.range decode := by
    intro X hX
    obtain ⟨m, f, hloc, rfl⟩ := isLocalSource_iff.mp hX
    rw [isLocalMap_iff] at hloc
    choose S hScard hSdep using hloc
    let R : Finset (Fin m) := Finset.univ.biUnion S
    have hR_card : R.card ≤ d * n := by
      calc R.card ≤ ∑ j : Fin n, (S j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin n, d := Finset.sum_le_sum fun j _ => hScard j
        _ = d * n := by simp [mul_comm]
    let eR : R ↪ Fin (d * n) :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe R)).toEmbedding.trans
        (Fin.castLEOrderEmb hR_card).toEmbedding
    have hfactor := uniform_map_eq_of_dependsOn f R
      (fun x y hxy => funext fun j => hSdep j x y fun i hi =>
        hxy i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩)) eR
    -- For each `j`, push `S j ⊆ R` into `Fin (d * n)` and pad to exact cardinality `d`.
    have hex_j : ∀ j : Fin n,
        ∃ T : {T : Finset (Fin (d * n)) // T.card = d},
          ∃ tbl : (Fin d → ZMod 2) → ZMod 2,
            ∀ z : Fin (d * n) → ZMod 2,
              tbl (fun t => z (T.1.orderIsoOfFin T.2 t)) =
                f (fun i => if hi : i ∈ R then z (eR ⟨i, hi⟩) else 0) j := by
      intro j
      let Sj' : Finset (Fin (d * n)) :=
        (S j).attach.image fun i => eR ⟨i.1, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, i.2⟩⟩
      have hSj'_card : Sj'.card ≤ d :=
        (Finset.card_image_le.trans (by rw [Finset.card_attach])).trans (hScard j)
      have hrem : d - Sj'.card ≤ (Finset.univ \ Sj').card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have hd_le : d ≤ d * n := Nat.le_mul_of_pos_right d hn
        omega
      obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq hrem
      let Tj : Finset (Fin (d * n)) := Sj' ∪ P
      have hdisj : Disjoint Sj' P :=
        Finset.disjoint_left.mpr fun a ha1 ha2 => (Finset.mem_sdiff.mp (hP_sub ha2)).2 ha1
      have hTj_card : Tj.card = d := by
        rw [Finset.card_union_of_disjoint hdisj, hP_card]; omega
      let emb := Tj.orderIsoOfFin hTj_card
      let tbl : (Fin d → ZMod 2) → ZMod 2 := fun v =>
        f (fun i => if hi : i ∈ R then
            if hmem : eR ⟨i, hi⟩ ∈ Tj then v (emb.symm ⟨eR ⟨i, hi⟩, hmem⟩) else 0
          else 0) j
      refine ⟨⟨Tj, hTj_card⟩, tbl, fun z => ?_⟩
      refine hSdep j _ _ fun i hi => ?_
      have hiR : i ∈ R := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩
      have he_mem : eR ⟨i, hiR⟩ ∈ Tj := Finset.mem_union_left P
        (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
      simp only [hiR, he_mem, ↓reduceDIte]
      have happly := emb.apply_symm_apply ⟨eR ⟨i, hiR⟩, he_mem⟩
      exact congrArg z (congrArg Subtype.val happly)
    choose T tbl htbl using hex_j
    refine ⟨fun j => (T j, tbl j), ?_⟩
    rw [hfactor]
    dsimp only [decode]
    congr 1
    funext z
    ext j
    exact htbl j z
  refine ⟨(Set.finite_range decode).subset hsub, ?_⟩
  have hncard : ({X : PMF (Fin n → ZMod 2) | IsLocalSource n d X}).ncard ≤ Fintype.card Code :=
    (Set.ncard_le_ncard hsub (Set.finite_range decode)).trans (ncard_range_le_card decode)
  have hcard_code : Fintype.card Code = (Nat.choose (d * n) d * 2 ^ (2 ^ d)) ^ n := by
    have hpowset : Fintype.card {T : Finset (Fin (d * n)) // T.card = d} =
      Nat.choose (d * n) d := by
      have heq : Fintype.card {T : Finset (Fin (d * n)) // T.card = d} =
          (Finset.powersetCard d (Finset.univ : Finset (Fin (d * n)))).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun T => ⟨T.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.2⟩⟩
            invFun := fun T => ⟨T.1, (Finset.mem_powersetCard.mp T.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have htbl : Fintype.card ((Fin d → ZMod 2) → ZMod 2) = 2 ^ (2 ^ d) := by
      simp [ZMod.card]
    simp [Code, Fintype.card_prod, hpowset, htbl]
  have hnat : (Nat.choose (d * n) d * 2 ^ (2 ^ d)) ^ n ≤ (n ^ (2 * d) * 2 ^ (2 ^ d)) ^ n :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (choose_mul_le_pow_two_mul hn)) n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrhs_eq : ((n ^ (2 * d) * 2 ^ (2 ^ d)) ^ n : ℝ) =
      (2 : ℝ) ^ ((2 ^ d * n : ℝ) + 2 * d * n * Real.logb 2 n) := by
    have hn_log : (n : ℝ) = (2 : ℝ) ^ Real.logb 2 n :=
      (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm ((n : ℝ) ^ _)]
    conv_lhs => rw [hn_log]
    rw [← Real.rpow_natCast (2 : ℝ) (2 ^ d * n), ← Real.rpow_natCast _ (2 * d * n),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  calc (({X : PMF (Fin n → ZMod 2) | IsLocalSource n d X}).ncard : ℝ)
      ≤ (Fintype.card Code : ℝ) := by exact_mod_cast hncard
    _ = ((Nat.choose (d * n) d * 2 ^ (2 ^ d)) ^ n : ℝ) := by exact_mod_cast hcard_code
    _ ≤ ((n ^ (2 * d) * 2 ^ (2 ^ d)) ^ n : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ ((2 ^ d * n : ℝ) + 2 * d * n * Real.logb 2 n) := hrhs_eq

/-- Variables appearing at internal nodes of a `Cslib.DecisionTree`. -/
private def treeVars {ι β : Type*} [DecidableEq ι] : Cslib.DecisionTree ι β → Finset ι
  | .leaf _ => ∅
  | .node i t₀ t₁ => insert i (treeVars t₀ ∪ treeVars t₁)

private theorem card_treeVars_le {ι β : Type*} [DecidableEq ι] (t : Cslib.DecisionTree ι β) :
    (treeVars t).card ≤ 2 ^ t.depth - 1 := by
  induction t with
  | leaf b => simp [treeVars]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [treeVars, Cslib.DecisionTree.depth_node]
    have h0 : 2 ^ t₀.depth ≤ 2 ^ max t₀.depth t₁.depth :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_left _ _)
    have h1 : 2 ^ t₁.depth ≤ 2 ^ max t₀.depth t₁.depth :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_right _ _)
    have hpos : 1 ≤ 2 ^ max t₀.depth t₁.depth := Nat.one_le_pow _ _ (by decide : 0 < 2)
    have hcard : (insert i (treeVars t₀ ∪ treeVars t₁)).card ≤
        1 + (treeVars t₀).card + (treeVars t₁).card := by
      have h1' := Finset.card_insert_le i (treeVars t₀ ∪ treeVars t₁)
      have h2' := Finset.card_union_le (treeVars t₀) (treeVars t₁)
      omega
    rw [pow_succ']
    omega

private theorem eval_eq_of_eq_on_treeVars {ι β : Type*} [DecidableEq ι]
    (t : Cslib.DecisionTree ι β) {x y : ι → Bool}
    (h : ∀ i ∈ treeVars t, x i = y i) : t.eval x = t.eval y := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [Cslib.DecisionTree.eval_node]
    have hi : x i = y i := h i (Finset.mem_insert_self i _)
    rw [hi]
    cases y i
    · exact ih₀ fun j hj => h j (Finset.mem_insert_of_mem (Finset.mem_union_left _ hj))
    · exact ih₁ fun j hj => h j (Finset.mem_insert_of_mem (Finset.mem_union_right _ hj))

/-- Full binary decision tree of exact depth `k` on `m'` variables. -/
private inductive FullTree (m' : ℕ) : ℕ → Type
  | leaf : Bool → FullTree m' 0
  | node {k : ℕ} : Fin m' → FullTree m' k → FullTree m' k → FullTree m' (k + 1)

private def FullTree.eval {m' : ℕ} : ∀ {k : ℕ}, FullTree m' k → (Fin m' → Bool) → Bool
  | _, .leaf b, _ => b
  | _, .node i t₀ t₁, x => cond (x i) (t₁.eval x) (t₀.eval x)

private def fullTreeEquivZero (m' : ℕ) : FullTree m' 0 ≃ Bool where
  toFun | .leaf b => b
  invFun b := .leaf b
  left_inv t := by cases t; rfl
  right_inv _ := rfl

private def fullTreeEquivSucc (m' k : ℕ) :
    FullTree m' (k + 1) ≃ Fin m' × FullTree m' k × FullTree m' k where
  toFun | .node i t₀ t₁ => (i, t₀, t₁)
  invFun p := .node p.1 p.2.1 p.2.2
  left_inv t := by cases t; rfl
  right_inv _ := rfl

private instance instFintypeFullTree (m' : ℕ) : ∀ k : ℕ, Fintype (FullTree m' k)
  | 0 => Fintype.ofEquiv Bool (fullTreeEquivZero m').symm
  | k + 1 =>
    let _ := instFintypeFullTree m' k
    Fintype.ofEquiv (Fin m' × FullTree m' k × FullTree m' k) (fullTreeEquivSucc m' k).symm

private theorem card_fullTree (m' k : ℕ) :
    Fintype.card (FullTree m' k) = m' ^ (2 ^ k - 1) * 2 ^ (2 ^ k) := by
  induction k with
  | zero =>
    rw [Fintype.card_congr (fullTreeEquivZero m')]
    simp
  | succ k ih =>
    rw [Fintype.card_congr (fullTreeEquivSucc m' k), Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, ih]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have h1 : 1 + ((2 ^ k - 1) + (2 ^ k - 1)) = 2 ^ (k + 1) - 1 := by
      rw [pow_succ']; omega
    have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']; omega
    calc m' * (m' ^ (2 ^ k - 1) * 2 ^ 2 ^ k * (m' ^ (2 ^ k - 1) * 2 ^ 2 ^ k))
        = (m' ^ 1 * (m' ^ (2 ^ k - 1) * m' ^ (2 ^ k - 1))) * (2 ^ 2 ^ k * 2 ^ 2 ^ k) := by ring
      _ = m' ^ (1 + ((2 ^ k - 1) + (2 ^ k - 1))) * 2 ^ (2 ^ k + 2 ^ k) := by
          rw [pow_add, pow_add, pow_add]
      _ = m' ^ (2 ^ (k + 1) - 1) * 2 ^ 2 ^ (k + 1) := by rw [h1, h2]

private def padTree {m' : ℕ} (hm' : 0 < m') :
    ∀ (k : ℕ) (t : Cslib.DecisionTree (Fin m') Bool), t.depth ≤ k → FullTree m' k
  | 0, .leaf b, _ => .leaf b
  | 0, .node _ _ _, h => absurd h (by simp)
  | k + 1, .leaf b, _ =>
    let sub := padTree hm' k (.leaf b) (Nat.zero_le k)
    .node ⟨0, hm'⟩ sub sub
  | k + 1, .node i t₀ t₁, h =>
    .node i
      (padTree hm' k t₀ (le_trans (le_max_left _ _) (Nat.succ_le_succ_iff.mp h)))
      (padTree hm' k t₁ (le_trans (le_max_right _ _) (Nat.succ_le_succ_iff.mp h)))

private theorem eval_padTree {m' : ℕ} (hm' : 0 < m') :
    ∀ (k : ℕ) (t : Cslib.DecisionTree (Fin m') Bool) (h : t.depth ≤ k) (x : Fin m' → Bool),
      (padTree hm' k t h).eval x = t.eval x
  | 0, .leaf _, _, _ => rfl
  | 0, .node _ _ _, h, _ => absurd h (by simp)
  | k + 1, .leaf b, _, x => by
    simp only [padTree, FullTree.eval]
    cases x ⟨0, hm'⟩ <;> exact eval_padTree hm' k (.leaf b) (Nat.zero_le k) x
  | k + 1, .node i t₀ t₁, h, x => by
    simp only [padTree, FullTree.eval, Cslib.DecisionTree.eval_node]
    cases x i
    · exact eval_padTree hm' k t₀ _ x
    · exact eval_padTree hm' k t₁ _ x

/-- **Proposition 2.6(b) (`prop:countingSources`)**: for `n, d ≥ 1`, the set of depth-`d` decision
forest sources over `𝔽_2^n` is finite and has cardinality at most `2^{(d + log₂ n) 2^{d+1} n}`. -/
theorem card_decisionForestSources_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ({X : PMF (Fin n → ZMod 2) | IsDecisionForestSource n d X}).Finite ∧
    (({X : PMF (Fin n → ZMod 2) | IsDecisionForestSource n d X}).ncard : ℝ) ≤
      (2 : ℝ) ^ (((d : ℝ) + Real.logb 2 n) * (2 : ℝ) ^ (d + 1) * n) := by
  classical
  set m' := n * 2 ^ d
  have hm' : 0 < m' := Nat.mul_pos hn (Nat.pow_pos (by decide : 0 < 2))
  let Code := Fin n → FullTree m' d
  let decode : Code → PMF (Fin n → ZMod 2) := fun c =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin m' → ZMod 2)).map fun z j =>
      boolEquivZMod2 ((c j).eval ((bitStringEquivF2 m').symm z))
  have hsub : {X : PMF (Fin n → ZMod 2) | IsDecisionForestSource n d X} ⊆ Set.range decode := by
    intro X hX
    obtain ⟨m, f, hfor, rfl⟩ := isDecisionForestSource_iff.mp hX
    rw [isDecisionForestMap_iff] at hfor
    choose tr htr_d htr_eval using hfor
    let R : Finset (Fin m) := Finset.univ.biUnion fun j => treeVars (tr j)
    have hR_card : R.card ≤ m' := by
      calc R.card ≤ ∑ j : Fin n, (treeVars (tr j)).card := Finset.card_biUnion_le
        _ ≤ ∑ j : Fin n, (2 ^ (tr j).depth - 1) :=
            Finset.sum_le_sum fun j _ => card_treeVars_le (tr j)
        _ ≤ ∑ _j : Fin n, 2 ^ d := Finset.sum_le_sum fun j _ =>
            (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (htr_d j))
        _ = m' := by simp [m']
    let eR : R ↪ Fin m' :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe R)).toEmbedding.trans
        (Fin.castLEOrderEmb hR_card).toEmbedding
    have hdep : ∀ x y : Fin m → ZMod 2, (∀ i ∈ R, x i = y i) → f x = f y := by
      intro x y hxy
      ext j
      rw [← htr_eval j x, ← htr_eval j y]
      congr 1
      refine eval_eq_of_eq_on_treeVars (tr j) fun i hi => ?_
      have hiR : i ∈ R := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩
      rw [bitStringEquivF2_symm_apply, bitStringEquivF2_symm_apply, hxy i hiR]
    have hfactor := uniform_map_eq_of_dependsOn f R hdep eR
    let relabel : Fin m → Fin m' := fun i => if hi : i ∈ R then eR ⟨i, hi⟩ else ⟨0, hm'⟩
    refine ⟨fun j => padTree hm' d ((tr j).mapQueries relabel) (by simpa using htr_d j), ?_⟩
    rw [hfactor]
    dsimp only [decode]
    congr 1
    funext z
    ext j
    rw [eval_padTree, Cslib.DecisionTree.eval_mapQueries, ← htr_eval j]
    congr 1
    refine eval_eq_of_eq_on_treeVars (tr j) fun i hi => ?_
    have hiR : i ∈ R := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩
    change (bitStringEquivF2 m').symm z (relabel i) = _
    rw [bitStringEquivF2_symm_apply, bitStringEquivF2_symm_apply]
    simp [relabel, hiR]
  refine ⟨(Set.finite_range decode).subset hsub, ?_⟩
  have hncard : ({X : PMF (Fin n → ZMod 2) | IsDecisionForestSource n d X}).ncard ≤
      Fintype.card Code :=
    (Set.ncard_le_ncard hsub (Set.finite_range decode)).trans (ncard_range_le_card decode)
  have hcard_code : Fintype.card Code = (m' ^ (2 ^ d - 1) * 2 ^ (2 ^ d)) ^ n := by
    simp [Code, card_fullTree]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hm'_eq : (m' : ℝ) = (2 : ℝ) ^ ((d : ℝ) + Real.logb 2 n) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
      Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    push_cast [m']
    ring
  have hexp_le : (((d : ℝ) + Real.logb 2 n) * ((2 ^ d - 1 : ℕ) : ℝ) + (2 : ℝ) ^ d) * (n : ℝ) ≤
      ((d : ℝ) + Real.logb 2 n) * (2 : ℝ) ^ (d + 1) * (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) + Real.logb 2 n := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have h2 : ((2 ^ d - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ d := by
      exact_mod_cast Nat.sub_le (2 ^ d) 1
    have h3 : (2 : ℝ) ^ (d + 1) = (2 : ℝ) ^ d + (2 : ℝ) ^ d := by rw [pow_succ']; ring
    have hinner : ((d : ℝ) + Real.logb 2 n) * ((2 ^ d - 1 : ℕ) : ℝ) + (2 : ℝ) ^ d ≤
        ((d : ℝ) + Real.logb 2 n) * (2 : ℝ) ^ (d + 1) := by
      rw [h3]
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ d by positivity]
    exact mul_le_mul_of_nonneg_right hinner (le_of_lt hn_pos)
  calc (({X : PMF (Fin n → ZMod 2) | IsDecisionForestSource n d X}).ncard : ℝ)
      ≤ (Fintype.card Code : ℝ) := by exact_mod_cast hncard
    _ = ((m' : ℝ) ^ (2 ^ d - 1) * (2 : ℝ) ^ (2 ^ d)) ^ n := by exact_mod_cast hcard_code
    _ = (2 : ℝ) ^ ((((d : ℝ) + Real.logb 2 n) * ((2 ^ d - 1 : ℕ) : ℝ) +
      (2 : ℝ) ^ d) * (n : ℝ)) := by
        rw [hm'_eq, ← Real.rpow_natCast _ (2 ^ d - 1),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast (2 : ℝ) (2 ^ d),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_natCast _ n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; push_cast; ring
    _ ≤ (2 : ℝ) ^ (((d : ℝ) + Real.logb 2 n) * (2 : ℝ) ^ (d + 1) * n) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le

end CountingSources

/-! ### Proposition 2.7: Counting Polynomial Maps and `AC[⊕]` Circuits (`prop:countPolys`) -/

section CountingPolysAndCircuits

/-- Cardinality of `F2Poly m d` equals `2^{\binom{m}{\le d}}`. -/
theorem card_f2Poly (m d : ℕ) :
    Fintype.card (F2Poly m d) = 2 ^ chooseLe m d := by
  have h1 : Fintype.card (F2Poly m d) =
      Fintype.card (boundedExponents 2 m d → ZMod 2) :=
    Fintype.card_congr
      ((MvPolynomial.basisRestrictSupport (ZMod 2)
        (boundedExponents (Fintype.card (ZMod 2)) m d)).equivFun.toEquiv.trans
        (Equiv.arrowCongr (Equiv.cast (by simp [ZMod.card])) (Equiv.refl (ZMod 2))))
  rw [h1, Fintype.card_fun, ZMod.card, Fintype.card_congr (boundedExponentsEquiv 2 m d),
    Fintype.card_coe]
  have hgrid : (gridWeightLe (fun _ : Fin m => 2) d).card = chooseLe m d := by
    rw [← monomialCount_one m d, monomialCount_eq]
  rw [hgrid]

/-- **Proposition 2.7(a) (`prop:countPolys`)**: the number of degree-`d` maps `𝔽_2^m → 𝔽_2^n` is
at most `2^{n \binom{m}{\le d}}`. -/
theorem card_degreeMaps_le (m n d : ℕ) :
    ({f : (Fin m → ZMod 2) → (Fin n → ZMod 2) | IsDegreeMap d f}).ncard ≤
      2 ^ (n * chooseLe m d) := by
  let evalTuple : (Fin n → F2Poly m d) → ((Fin m → ZMod 2) → (Fin n → ZMod 2)) :=
    fun ps x j => MvPolynomial.eval x (ps j).1
  have hsub : {f : (Fin m → ZMod 2) → (Fin n → ZMod 2) | IsDegreeMap d f} ⊆
      Set.range evalTuple := by
    intro f hf
    choose ps hps using isDegreeMap_iff.mp hf
    exact ⟨ps, funext fun x => funext fun j => hps j x⟩
  have hle : ({f : (Fin m → ZMod 2) → (Fin n → ZMod 2) | IsDegreeMap d f}).ncard ≤
      Fintype.card (Fin n → F2Poly m d) :=
    (Set.ncard_le_ncard hsub (Set.finite_range evalTuple)).trans (ncard_range_le_card evalTuple)
  calc ({f : (Fin m → ZMod 2) → (Fin n → ZMod 2) | IsDegreeMap d f}).ncard
      ≤ Fintype.card (Fin n → F2Poly m d) := hle
    _ = (2 ^ chooseLe m d) ^ n := by simp [card_f2Poly]
    _ = 2 ^ (n * chooseLe m d) := by rw [← pow_mul, mul_comm]

/-- Canonical semantic descriptor for one `AC[⊕]` gate of unbounded fan-in: a 2-bit gate kind
(`0 = NOT`, `1 = AND`, `2 = OR`, `3 = XOR`) and a subset of earlier wires. -/
private abbrev CanonicalGate (m s : ℕ) := Fin 4 × (Fin (m + s) → Bool)

private def wireToIdx {m k s : ℕ} (hk : k ≤ s) : Cslib.Circuits.Wire m k → Fin (m + s)
  | .input i => ⟨i.val, by omega⟩
  | .gate g => ⟨m + g.val, by omega⟩

private theorem wireToIdx_injective {m k s : ℕ} (hk : k ≤ s) :
    Function.Injective (wireToIdx (m := m) hk) := by
  intro w₁ w₂ h
  cases w₁ <;> cases w₂ <;> simp only [wireToIdx, Fin.mk.injEq] at h
  · exact congrArg Cslib.Circuits.Wire.input (Fin.ext h)
  · omega
  · omega
  · exact congrArg Cslib.Circuits.Wire.gate (Fin.ext (by omega))

/-- Canonical evaluation of a `CanonicalGate` sequence on inputs `x : Fin m → Bool`. -/
private def evalCanonicalGates {m s : ℕ} (gates : Fin s → CanonicalGate m s)
    (x : Fin m → Bool) : ∀ k : ℕ, k ≤ s → Fin k → Bool
  | 0, _, j => j.elim0
  | k + 1, hk, j =>
    let prior := evalCanonicalGates gates x k (Nat.le_of_succ_le hk)
    let val (idx : Fin (m + s)) : Bool :=
      if h1 : idx.val < m then x ⟨idx.val, h1⟩
      else if h2 : idx.val - m < k then prior ⟨idx.val - m, h2⟩
      else false
    let g := gates ⟨k, hk⟩
    let out : Bool :=
      match g.1.val with
      | 0 => -- NOT of the smallest selected wire
        match Finset.univ.filter (fun idx : Fin (m + s) => g.2 idx = true) |>.min with
        | some idx => !(val idx)
        | none => false
      | 1 => decide (∀ idx : Fin (m + s), g.2 idx = true → val idx = true)
      | 2 => decide (∃ idx : Fin (m + s), g.2 idx = true ∧ val idx = true)
      | _ => decide (((Finset.univ.filter fun idx : Fin (m + s) =>
          g.2 idx = true ∧ val idx = true).card) % 2 ≠ 0)
    Fin.lastCases out prior j

/-- Parity of `v ∘ wires` depends only on the subset of wires appearing with odd multiplicity. -/
private theorem parity_wires_eq_odd_set {α : Type*} [Fintype α] [DecidableEq α]
    {a : ℕ} (wires : Fin a → α) (v : α → Bool) :
    ((Finset.univ.filter fun j : Fin a => v (wires j) = true).card % 2 ≠ 0) ↔
    ((Finset.univ.filter fun w : α =>
      (Finset.univ.filter fun j : Fin a => wires j = w).card % 2 ≠ 0 ∧
        v w = true).card % 2 ≠ 0) := by
  classical
  have hpart : (Finset.univ.filter fun j : Fin a => v (wires j) = true).card =
      ∑ w ∈ Finset.univ.filter (fun w : α => v w = true),
        (Finset.univ.filter fun j : Fin a => wires j = w).card := by
    have hmaps : ∀ j ∈ Finset.univ.filter (fun j : Fin a => v (wires j) = true),
        wires j ∈ Finset.univ.filter (fun w : α => v w = true) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun w hw => ?_
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ (Finset.mem_filter.mp hw).2, h⟩
  have hmod : (∑ w ∈ Finset.univ.filter (fun w : α => v w = true),
        (Finset.univ.filter fun j : Fin a => wires j = w).card) % 2 =
      (Finset.univ.filter fun w : α =>
        (Finset.univ.filter fun j : Fin a => wires j = w).card % 2 ≠ 0 ∧ v w = true).card % 2 := by
    rw [Finset.sum_nat_mod]
    have hsum_eq : ∑ w ∈ Finset.univ.filter (fun w : α => v w = true),
          (Finset.univ.filter fun j : Fin a => wires j = w).card % 2 =
        (Finset.univ.filter fun w : α =>
          (Finset.univ.filter fun j : Fin a => wires j = w).card % 2 ≠ 0 ∧ v w = true).card := by
      have heq_f : (Finset.univ.filter fun w : α => v w = true).filter
          (fun w : α => (Finset.univ.filter fun j : Fin a => wires j = w).card % 2 ≠ 0) =
          Finset.univ.filter fun w : α =>
            (Finset.univ.filter fun j : Fin a => wires j = w).card % 2 ≠ 0 ∧ v w = true := by
        ext w; simp [and_comm]
      conv_rhs => rw [← heq_f, Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hlt : (Finset.univ.filter fun j : Fin a => wires j = w).card % 2 < 2 :=
        Nat.mod_lt _ (by decide)
      split_ifs with h <;> omega
    rw [hsum_eq]
  rw [hpart, hmod]

/-- Every `AC[⊕]` program of size `k ≤ s` is faithfully simulated by a canonical gate table. -/
private theorem exists_canonicalGates_of_program {m s : ℕ} :
    ∀ {k : ℕ} (hk : k ≤ s) (p : Cslib.Circuits.Program ACPlusSignature m k),
      ∃ gates : Fin s → CanonicalGate m s,
        ∀ (x : Fin m → Bool) (g : Fin k),
          evalCanonicalGates gates x k hk g = p.eval acPlusInterpretation x g
  | 0, hk, .empty => ⟨fun _ => (0, fun _ => false), fun _ g => g.elim0⟩
  | k + 1, hk, .gate p line => by
    classical
    obtain ⟨gates₀, hgates₀⟩ := exists_canonicalGates_of_program (Nat.le_of_succ_le hk) p
    rcases line with ⟨op, wires⟩
    let newGate : CanonicalGate m s :=
      match op, wires with
      | .ac .not, wires =>
        (0, fun idx => decide (idx = wireToIdx (Nat.le_of_succ_le hk) (wires 0)))
      | .ac (.and _), wires =>
        (1, fun idx => decide (∃ j, wireToIdx (Nat.le_of_succ_le hk) (wires j) = idx))
      | .ac (.or _), wires =>
        (2, fun idx => decide (∃ j, wireToIdx (Nat.le_of_succ_le hk) (wires j) = idx))
      | .gate _, wires =>
        (3, fun idx => decide
          (((Finset.univ.filter fun j =>
            wireToIdx (Nat.le_of_succ_le hk) (wires j) = idx).card) % 2 ≠ 0))
    let gates : Fin s → CanonicalGate m s := fun i =>
      if i.val = k then newGate else gates₀ i
    have hprefix : ∀ (j : ℕ) (hj : j ≤ k) (x : Fin m → Bool) (g : Fin j),
        evalCanonicalGates gates x j (hj.trans (Nat.le_of_succ_le hk)) g =
          evalCanonicalGates gates₀ x j (hj.trans (Nat.le_of_succ_le hk)) g := by
      intro j
      induction j with
      | zero => intro _ _ g; exact g.elim0
      | succ j ih =>
        intro hj x g
        refine Fin.lastCases ?_ (fun g' => ?_) g
        · have hjne : j ≠ k := by omega
          have hgk : gates ⟨j, hj.trans (Nat.le_of_succ_le hk)⟩ =
              gates₀ ⟨j, hj.trans (Nat.le_of_succ_le hk)⟩ := by simp [gates, hjne]
          simp only [evalCanonicalGates, Fin.lastCases_last, hgk]
          have hpri :
              evalCanonicalGates gates x j (Nat.le_of_succ_le (hj.trans (Nat.le_of_succ_le hk))) =
              evalCanonicalGates gates₀ x j (Nat.le_of_succ_le (hj.trans (Nat.le_of_succ_le hk))) :=
            funext fun g' => ih (Nat.le_of_succ_le hj) x g'
          simp_rw [hpri]
        · simpa [evalCanonicalGates] using ih (Nat.le_of_succ_le hj) x g'
    refine ⟨gates, fun x g => ?_⟩
    refine Fin.lastCases ?_ (fun g' => ?_) g
    · rw [Cslib.Circuits.Program.eval_gate_last]
      have hpri : evalCanonicalGates gates x k (Nat.le_of_succ_le hk) =
          p.eval acPlusInterpretation x :=
        funext fun g' => (hprefix k le_rfl x g').trans (hgates₀ x g')
      have hval_wire : ∀ w : Cslib.Circuits.Wire m k,
          (let idx := wireToIdx (Nat.le_of_succ_le hk) w
           if h1 : idx.val < m then x ⟨idx.val, h1⟩
           else if h2 : idx.val - m < k then
             evalCanonicalGates gates x k (Nat.le_of_succ_le hk) ⟨idx.val - m, h2⟩
           else false) =
          Cslib.Circuits.Wire.elim x (p.eval acPlusInterpretation x) w := by
        intro w
        cases w with
        | input i => simp [wireToIdx]
        | gate g' =>
          have hnot : ¬ m + g'.val < m := by omega
          have hsub : m + g'.val - m < k := by omega
          simp only [wireToIdx, hnot, ↓reduceDIte, hsub, Cslib.Circuits.Wire.elim_gate, hpri]
          congr 1; exact Fin.ext (by dsimp; omega)
      have hgk : gates ⟨k, hk⟩ = newGate := by simp [gates]
      simp only [evalCanonicalGates, Fin.lastCases_last, hgk]
      cases op with
      | ac op' =>
        cases op' with
        | not =>
          dsimp only [newGate]
          simp only [Cslib.Circuits.Line.eval, acPlusInterpretation_ac,
            Cslib.Circuits.Boolean.Unbounded.interpretation_not]
          have hfilt : (Finset.univ.filter fun idx : Fin (m + s) =>
              decide (idx = wireToIdx (Nat.le_of_succ_le hk) (wires 0)) = true) =
              {wireToIdx (Nat.le_of_succ_le hk) (wires 0)} := by
            ext idx; simp
          rw [hfilt, Finset.min_singleton]
          exact congrArg (!·) (hval_wire (wires 0))
        | and a =>
          dsimp only [newGate]
          simp only [Cslib.Circuits.Line.eval, acPlusInterpretation_ac,
            Cslib.Circuits.Boolean.Unbounded.interpretation_and, Function.comp_apply]
          exact decide_eq_decide.mpr ⟨fun hall j => by
            rw [← hval_wire (wires j)]
            exact hall (wireToIdx (Nat.le_of_succ_le hk) (wires j)) (decide_eq_true ⟨j, rfl⟩),
            fun hall idx hidx => by
              simp only [decide_eq_true_eq] at hidx
              obtain ⟨j, rfl⟩ := hidx
              rw [hval_wire (wires j)]
              exact hall j⟩
        | or a =>
          dsimp only [newGate]
          simp only [Cslib.Circuits.Line.eval, acPlusInterpretation_ac,
            Cslib.Circuits.Boolean.Unbounded.interpretation_or, Function.comp_apply]
          exact decide_eq_decide.mpr ⟨fun ⟨idx, hidx, hval⟩ => by
            simp only [decide_eq_true_eq] at hidx
            obtain ⟨j, rfl⟩ := hidx
            exact ⟨j, (hval_wire (wires j)).symm.trans hval⟩,
            fun ⟨j, hj⟩ =>
              ⟨wireToIdx (Nat.le_of_succ_le hk) (wires j), decide_eq_true ⟨j, rfl⟩,
                (hval_wire (wires j)).trans hj⟩⟩
      | gate a =>
        dsimp only [newGate]
        simp only [Cslib.Circuits.Line.eval, acPlusInterpretation_gate,
          Cslib.Circuits.Boolean.modGate, Function.comp_apply]
        let val : Fin (m + s) → Bool := fun idx =>
          if h1 : idx.val < m then x ⟨idx.val, h1⟩
          else if h2 : idx.val - m < k then
            evalCanonicalGates gates x k (Nat.le_of_succ_le hk) ⟨idx.val - m, h2⟩
          else false
        have hcomp : ∀ j : Fin a,
            val (wireToIdx (Nat.le_of_succ_le hk) (wires j)) =
              Cslib.Circuits.Wire.elim x (p.eval acPlusInterpretation x) (wires j) :=
          fun j => hval_wire (wires j)
        have hpar :=
          parity_wires_eq_odd_set (fun j => wireToIdx (Nat.le_of_succ_le hk) (wires j)) val
        simp_rw [hcomp] at hpar
        exact decide_eq_decide.mpr (by simpa [val] using hpar.symm)
    · rw [Cslib.Circuits.Program.eval_gate_castSucc]
      simpa [evalCanonicalGates] using (hprefix k le_rfl x g').trans (hgates₀ x g')

/-- **Proposition 2.7(b) (`prop:countPolys`, general size `s ≥ n ≥ 1, m ≥ 1`)**: the number of
functions `𝔽_2^m → 𝔽_2^n` computed by size-`≤ s` `AC[⊕]` circuits is at most `2^{4 s (s + m)}`. -/
theorem card_acPlusCircuitMaps_le {m n s : ℕ} (hm : 1 ≤ m) (hs : n ≤ s) :
    ({f : (Fin m → ZMod 2) → (Fin n → ZMod 2) | IsACPlusCircuitMap s f}).ncard ≤
      2 ^ (4 * s * (s + m)) := by
  classical
  let Code := (Fin s → CanonicalGate m s) × (Fin n → Fin (m + s))
  let decode : Code → ((Fin m → ZMod 2) → (Fin n → ZMod 2)) := fun c x =>
    bitStringEquivF2 n fun o =>
      let idx := c.2 o
      let xb := (bitStringEquivF2 m).symm x
      if h1 : idx.val < m then xb ⟨idx.val, h1⟩
      else evalCanonicalGates c.1 xb s le_rfl ⟨idx.val - m, by omega⟩
  have hsub : {f : (Fin m → ZMod 2) → (Fin n → ZMod 2) | IsACPlusCircuitMap s f} ⊆
      Set.range decode := by
    intro f hf
    obtain ⟨C, hCsize, hCeval⟩ := isACPlusCircuitMap_iff.mp hf
    obtain ⟨gates, hgates⟩ := exists_canonicalGates_of_program hCsize C.program
    refine ⟨(gates, fun o => wireToIdx hCsize (C.outputs o)), funext fun x => ?_⟩
    rw [← hCeval x]
    dsimp only [decode]
    congr 1
    funext o
    simp only [circuit_eval_apply]
    have hstab : ∀ (t : ℕ) (ht : t ≤ s) (k : ℕ) (hk : k ≤ t) (g : Fin k),
        evalCanonicalGates gates ((bitStringEquivF2 m).symm x) t ht ⟨g.val, by omega⟩ =
          evalCanonicalGates gates ((bitStringEquivF2 m).symm x) k (hk.trans ht) g := by
      intro t
      induction t with
      | zero =>
        intro _ k hk g
        exact absurd (Nat.lt_of_lt_of_le g.isLt hk) (Nat.not_lt_zero _)
      | succ t ih =>
        intro ht k hk g
        rcases eq_or_lt_of_le hk with rfl | hlt
        · rfl
        · have hlast : (⟨g.val, by omega⟩ : Fin (t + 1)) =
              (⟨g.val, by omega⟩ : Fin t).castSucc := rfl
          rw [hlast]
          simp only [evalCanonicalGates, Fin.lastCases_castSucc]
          exact ih (Nat.le_of_succ_le ht) k (Nat.le_of_lt_succ hlt) g
    have hmain : ∀ w : Cslib.Circuits.Wire m C.size,
        (let idx := wireToIdx hCsize w
         let xb := (bitStringEquivF2 m).symm x
         if h1 : idx.val < m then xb ⟨idx.val, h1⟩
         else evalCanonicalGates gates xb s le_rfl ⟨idx.val - m, by omega⟩) =
        Cslib.Circuits.Wire.elim ((bitStringEquivF2 m).symm x)
          (C.program.eval acPlusInterpretation ((bitStringEquivF2 m).symm x)) w := by
      intro w
      cases w with
      | input i => simp [wireToIdx]
      | gate g =>
        have hnot : ¬ m + g.val < m := by omega
        simp only [wireToIdx, hnot, ↓reduceDIte, Cslib.Circuits.Wire.elim_gate]
        have hidx : (⟨m + g.val - m, by omega⟩ : Fin s) = ⟨g.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, hstab s le_rfl C.size hCsize g, hgates]
    exact hmain (C.outputs o)
  have hle : ({f : (Fin m → ZMod 2) → (Fin n → ZMod 2) | IsACPlusCircuitMap s f}).ncard ≤
      Fintype.card Code :=
    (Set.ncard_le_ncard hsub (Set.finite_range decode)).trans (ncard_range_le_card decode)
  have hcard_code : Fintype.card Code = (4 * 2 ^ (m + s)) ^ s * (m + s) ^ n := by
    simp [Code, CanonicalGate, Fintype.card_prod, Fintype.card_bool]
  have hlin_pow : m + s ≤ 2 ^ (m + s) := le_of_lt (Nat.lt_two_pow_self)
  have hbound : (4 * 2 ^ (m + s)) ^ s * (m + s) ^ n ≤ 2 ^ (4 * s * (s + m)) := by
    have h4 : (4 : ℕ) * 2 ^ (m + s) = 2 ^ (m + s + 2) := by
      rw [pow_add]; ring
    rw [h4, ← pow_mul]
    calc 2 ^ ((m + s + 2) * s) * (m + s) ^ n
        ≤ 2 ^ ((m + s + 2) * s) * (2 ^ (m + s)) ^ n :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlin_pow n)
      _ = 2 ^ ((m + s + 2) * s + (m + s) * n) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (4 * s * (s + m)) := by
          refine Nat.pow_le_pow_right (by decide : 1 ≤ 2) ?_
          nlinarith
  exact hle.trans (hcard_code ▸ hbound)

/-- **Proposition 2.7(b) (`prop:countPolys`, `s = n^d` specialization)**: for `m, n, d ≥ 1`, the
number of functions `𝔽_2^m → 𝔽_2^n` computed by size-`≤ n^d` `AC[⊕]` circuits is at most
`2^{4 n^d (n^d + m)}`. -/
theorem card_acPlusCircuitMaps_pow_le {m n d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    ({f : (Fin m → ZMod 2) → (Fin n → ZMod 2) | IsACPlusCircuitMap (n ^ d) f}).ncard ≤
      2 ^ (4 * n ^ d * (n ^ d + m)) :=
  card_acPlusCircuitMaps_le hm (Nat.le_self_pow (by omega : d ≠ 0) n)

end CountingPolysAndCircuits

end Papers.arxiv_2405_10277
