module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v1, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13230.SingerOrbitsProps
public import Papers.arxiv_2405_13230.SplitCayleyGeometry

import Mathlib.Tactic.FinCases

/-!
# Singer Subgroup $K$-Orbits, $(6, 2, 1, 0; 2)$ $q$-Deza Graphs, and Stabilizers

Formalizes Example `\label{ex:singer}` (`lines 492–524`) and the $(6t, 2, 1, 0; 2)$ corollary
(`lines 599–601`) of Crnković, De Boeck, Pavese, and Švob, *$q$-Analogs of divisible design graphs
and Deza graphs* (`main.tex`), under standard Lean axioms,
re-exporting the $11$-orbit decomposition and classification from
`Papers.arxiv_2405_13230.SingerOrbitsProps` and proving the exact stabilizer
$\mathrm{Stab}(K \cdot \ell_1) = K$, non-equivalence with the split Cayley graph, and the
$(6t, 2, 1, 0; 2)$ extension.

## Main declarations

- `Papers.arxiv_2405_13230.stabilizerGL_singerDezaGraph1`,
  `Papers.arxiv_2405_13230.stabilizerPGL_singerDezaGraph1`,
  `Papers.arxiv_2405_13230.natCard_stabilizerPGL_singerDezaGraph1`: exact stabilizers in
  $\mathrm{GL}(6, 2)$ and $\mathrm{PGL}(6, 2)$ of `singerDezaGraph1` ($|K| = 63$).
- `Papers.arxiv_2405_13230.not_projEquiv_singerDezaGraph1_splitCayleyGraph`: separation of
  `singerDezaGraph1` from `splitCayleyGraph` ($63 \ne 12096$).
- `Papers.arxiv_2405_13230.exists_isQDeza_six_mul_two_one_zero`: existence of
  non-strongly-regular $(6t, 2, 1, 0; 2)$ $q$-Deza graphs for every $t \ge 1$.
-/

public section
namespace Papers.arxiv_2405_13230
open PaperLib.SubspaceGraph
open scoped Matrix

section StabilizerAndCorollary

private def adj2 (x y : Fin 64) : Bool := (singerDeza1Nhd x).contains y

private lemma adj2_zero_iff : ∀ z : Fin 64, adj2 0 z = false ∧ adj2 z 0 = false := by
  decide

private lemma vec6Equiv_e0Vec6 : vec6Equiv e0Vec6 = 1 := by
  rw [e0Vec6_def]; decide

private lemma vec6Equiv_symm_ne_zero {a : Fin 64} (ha : a ≠ 0) : vec6Equiv.symm a ≠ 0 :=
  fun h ↦ ha (by simpa [vec6Equiv_zero] using congrArg vec6Equiv h)

private lemma adj2_iff {u v : Fin 6 → ZMod 2} (hu : u ≠ 0) (hv : v ≠ 0) :
    adj2 (vec6Equiv u) (vec6Equiv v) = true ↔
      Adj singerDezaGraph1 (lineVertex (ZMod 2) hu) (lineVertex (ZMod 2) hv) := by
  rw [adj2, List.contains_iff_mem, mem_singerDeza1Nhd_iff hu hv]

private lemma stab_e0_unique :
    (singerDeza1Nhd 1).all (fun u6 ↦
      ((singerDeza1Nhd 1).filter (fun u26 ↦ u26 != u6 && u26 != bitAdd6 1 u6)).all (fun u26 ↦
        ((singerDeza1Nhd u26).filter (fun y1 ↦ y1 != 1 && !adj2 1 y1)).all (fun y1 ↦
          let y2 := bitAdd6 y1 u6
          if adj2 1 y2 || adj2 y1 y2 then true else
          (singerDeza1Nhd (bitAdd6 1 y2)).all (fun y3 ↦
            let y4 := bitAdd6 (bitAdd6 u26 y1) y3
            if !(adj2 y1 (bitAdd6 1 (bitAdd6 y2 y3)) &&
                 adj2 y3 (bitAdd6 1 (bitAdd6 y2 y3)) &&
                 adj2 y4 (bitAdd6 u6 y3) &&
                 adj2 y2 (bitAdd6 1 y4) &&
                 !adj2 1 y4 && !adj2 y1 y4 && !adj2 y2 y4 && !adj2 y3 y4)
            then true else
              let y30 := bitAdd6 u6 (bitAdd6 u26 y1)
              (singerDeza1Nhd y30).all (fun y5 ↦
                if !(adj2 y5 (bitAdd6 1 y4) &&
                     adj2 y5 (bitAdd6 1 (bitAdd6 y1 (bitAdd6 y2 y3))) &&
                     adj2 (bitAdd6 1 y1) (bitAdd6 1 y5))
                then true else
                  decide (y1 = 2 && y2 = 4 && y3 = 8 && y4 = 16 && y5 = 32)))))) = true := by
  decide

private lemma bitVec6Mul_pow2 (m : Fin 6 → Fin 64) (i : Fin 6) :
    bitVec6Mul ⟨2 ^ i.1, by fin_cases i <;> decide⟩ m = m i := by
  fin_cases i <;> apply Fin.ext <;> simp [bitVec6Mul_val]

private lemma eq_one_of_stabilizerGL_deza1_fix_e0 {h : GL (Fin 6) (ZMod 2)}
    (hh : h ∈ stabilizerGL singerDezaGraph1)
    (he0 : mapVertex (rowEquiv h) (lineVertex (ZMod 2) e0Vec6_ne_zero) =
      lineVertex (ZMod 2) e0Vec6_ne_zero) : h = 1 := by
  let m : Fin 6 → Fin 64 := matrix6ToBit h.1
  let f : Fin 64 → Fin 64 := fun a ↦ bitVec6Mul a m
  have hf_eq : ∀ a : Fin 64, f a = vec6Equiv (rowEquiv h (vec6Equiv.symm a)) := fun a ↦ by
    rw [rowEquiv_apply, vec6Equiv_vecMul, vec6Equiv.apply_symm_apply]
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    rw [hf_eq, hf_eq] at hab
    exact vec6Equiv.symm.injective ((rowEquiv h).injective (vec6Equiv.injective hab))
  have hf0 : f 0 = 0 := by
    have h0 : vec6Equiv.symm (0 : Fin 64) = 0 := by decide
    rw [hf_eq, h0, map_zero, vec6Equiv_zero]
  have hf_add : ∀ a b : Fin 64, f (bitAdd6 a b) = bitAdd6 (f a) (f b) := fun a b ↦ by
    have hsum : vec6Equiv.symm (bitAdd6 a b) = vec6Equiv.symm a + vec6Equiv.symm b :=
      vec6Equiv.injective (by
        rw [vec6Equiv_add, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply,
          vec6Equiv.apply_symm_apply])
    rw [hf_eq, hsum, map_add, vec6Equiv_add, ← hf_eq, ← hf_eq]
  have hf1 : f 1 = 1 := by
    have hfix : rowEquiv h e0Vec6 ∈ (lineVertex (ZMod 2) e0Vec6_ne_zero).1 := by
      rw [← he0, coe_mapVertex, coe_lineVertex]
      exact Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)
    rw [coe_lineVertex, mem_span_singleton_zmod_two] at hfix
    have hr : rowEquiv h e0Vec6 = e0Vec6 :=
      hfix.resolve_left fun h0 ↦
        e0Vec6_ne_zero ((rowEquiv h).injective (h0.trans (map_zero _).symm))
    have h1 : vec6Equiv.symm (1 : Fin 64) = e0Vec6 := vec6Equiv.injective (by
      rw [vec6Equiv.apply_symm_apply, vec6Equiv_e0Vec6])
    rw [hf_eq, h1, hr, vec6Equiv_e0Vec6]
  have hf_adj : ∀ a b : Fin 64, adj2 (f a) (f b) = adj2 a b := fun a b ↦ by
    by_cases ha : a = 0
    · subst ha; simp [hf0, (adj2_zero_iff _).1]
    · by_cases hb : b = 0
      · subst hb; simp [hf0, (adj2_zero_iff _).2]
      · apply Bool.eq_iff_iff.mpr
        have heimg : (Submodule.map (rowEquiv h).toLinearMap) '' singerDezaGraph1 =
            singerDezaGraph1 := (mem_stabilizerGL_iff).mp hh
        let φ := simpleGraphIsoOfLinearEquiv (rowEquiv h) heimg
        let ua := vec6Equiv.symm a
        let ub := vec6Equiv.symm b
        have hua : ua ≠ 0 := vec6Equiv_symm_ne_zero ha
        have hub : ub ≠ 0 := vec6Equiv_symm_ne_zero hb
        have hra : rowEquiv h ua ≠ 0 := fun h0 ↦
          hua ((rowEquiv h).injective (h0.trans (map_zero _).symm))
        have hrb : rowEquiv h ub ≠ 0 := fun h0 ↦
          hub ((rowEquiv h).injective (h0.trans (map_zero _).symm))
        have hL := adj2_iff hra hrb
        have hR := adj2_iff hua hub
        rw [← hf_eq a, ← hf_eq b] at hL
        rw [vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply] at hR
        rw [hL, hR]
        have hφa : φ (lineVertex (ZMod 2) hua) = lineVertex (ZMod 2) hra := by
          apply Subtype.ext
          rw [simpleGraphIsoOfLinearEquiv_apply, coe_mapVertex, coe_lineVertex, coe_lineVertex,
            Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]
        have hφb : φ (lineVertex (ZMod 2) hub) = lineVertex (ZMod 2) hrb := by
          apply Subtype.ext
          rw [simpleGraphIsoOfLinearEquiv_apply, coe_mapVertex, coe_lineVertex, coe_lineVertex,
            Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]
        rw [← hφa, ← hφb, ← simpleGraph_adj, ← simpleGraph_adj]
        exact φ.map_rel_iff
  have ha_step : ∀ (x y : Fin 64) (b : Bool), adj2 x y = b →
      adj2 (f x) (f y) = b := fun x y b hxy ↦ (hf_adj x y).trans hxy
  have hm_nhd : ∀ x y : Fin 64, adj2 x y = true → y ∈ singerDeza1Nhd x := fun x y hxy ↦
    List.contains_iff_mem.mp hxy
  have h_u6 : f 6 ∈ singerDeza1Nhd 1 := hm_nhd 1 (f 6) (by
    rw [← hf1]; exact ha_step 1 6 true (by decide))
  have h_u26 : f 26 ∈ (singerDeza1Nhd 1).filter
      (fun u26 ↦ u26 != f 6 && u26 != bitAdd6 1 (f 6)) := by
    refine List.mem_filter.mpr ⟨hm_nhd 1 (f 26) (by
      rw [← hf1]; exact ha_step 1 26 true (by decide)), ?_⟩
    have h1 : f 26 ≠ f 6 := fun h0 ↦ absurd (hf_inj h0) (by decide)
    have h2 : f 26 ≠ bitAdd6 1 (f 6) := fun h0 ↦ by
      rw [← hf1, ← hf_add] at h0; exact absurd (hf_inj h0) (by decide)
    simp [h1, h2]
  have h_y1 : f 2 ∈ (singerDeza1Nhd (f 26)).filter
      (fun y1 ↦ y1 != 1 && !adj2 1 y1) := by
    refine List.mem_filter.mpr ⟨hm_nhd (f 26) (f 2) (ha_step 26 2 true (by decide)), ?_⟩
    have h1 : f 2 ≠ 1 := fun h0 ↦ absurd (hf_inj (h0.trans hf1.symm)) (by decide)
    have h2 : adj2 1 (f 2) = false := by rw [← hf1]; exact ha_step 1 2 false (by decide)
    simp [h1, h2]
  have heq_y2 : bitAdd6 (f 2) (f 6) = f 4 := by rw [← hf_add]; rfl
  have heq_y4 : bitAdd6 (bitAdd6 (f 26) (f 2)) (f 8) = f 16 := by
    rw [← hf_add, ← hf_add]; rfl
  have heq_y30 : bitAdd6 (f 6) (bitAdd6 (f 26) (f 2)) = f 30 := by
    rw [← hf_add, ← hf_add]; rfl
  have h_y3 : f 8 ∈ singerDeza1Nhd (bitAdd6 1 (f 4)) := hm_nhd _ _ (by
    rw [← hf1, ← hf_add]; exact ha_step 5 8 true (by decide))
  have h_y5 : f 32 ∈ singerDeza1Nhd (f 30) := hm_nhd _ _ (ha_step 30 32 true (by decide))
  have h0 := List.all_eq_true.mp stab_e0_unique (f 6) h_u6
  have h1 := List.all_eq_true.mp h0 (f 26) h_u26
  have h2 := List.all_eq_true.mp h1 (f 2) h_y1
  dsimp only at h2
  rw [heq_y2] at h2
  have h14 : adj2 1 (f 4) = false := by rw [← hf1]; exact ha_step 1 4 false (by decide)
  have h24 : adj2 (f 2) (f 4) = false := ha_step 2 4 false (by decide)
  rw [h14, h24, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 (f 8) h_y3
  rw [heq_y4, heq_y30] at h3
  have h_c1 : adj2 (f 2) (bitAdd6 1 (bitAdd6 (f 4) (f 8))) = true := by
    rw [← hf1, ← hf_add, ← hf_add]; exact ha_step 2 13 true (by decide)
  have h_c2 : adj2 (f 8) (bitAdd6 1 (bitAdd6 (f 4) (f 8))) = true := by
    rw [← hf1, ← hf_add, ← hf_add]; exact ha_step 8 13 true (by decide)
  have h_c3 : adj2 (f 16) (bitAdd6 (f 6) (f 8)) = true := by
    rw [← hf_add]; exact ha_step 16 14 true (by decide)
  have h_c4 : adj2 (f 4) (bitAdd6 1 (f 16)) = true := by
    rw [← hf1, ← hf_add]; exact ha_step 4 17 true (by decide)
  have h_c5 : adj2 1 (f 16) = false := by rw [← hf1]; exact ha_step 1 16 false (by decide)
  have h_c6 : adj2 (f 2) (f 16) = false := ha_step 2 16 false (by decide)
  have h_c7 : adj2 (f 4) (f 16) = false := ha_step 4 16 false (by decide)
  have h_c8 : adj2 (f 8) (f 16) = false := ha_step 8 16 false (by decide)
  simp only [h_c1, h_c2, h_c3, h_c4, h_c5, h_c6, h_c7, h_c8, Bool.not_false, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
  have h4 := List.all_eq_true.mp h3 (f 32) h_y5
  have h_d1 : adj2 (f 32) (bitAdd6 1 (f 16)) = true := by
    rw [← hf1, ← hf_add]; exact ha_step 32 17 true (by decide)
  have h_d2 : adj2 (f 32) (bitAdd6 1 (bitAdd6 (f 2) (bitAdd6 (f 4) (f 8)))) = true := by
    rw [← hf1, ← hf_add, ← hf_add, ← hf_add]; exact ha_step 32 15 true (by decide)
  have h_d3 : adj2 (bitAdd6 1 (f 2)) (bitAdd6 1 (f 32)) = true := by
    rw [← hf1, ← hf_add, ← hf_add]; exact ha_step 3 33 true (by decide)
  simp only [h_d1, h_d2, h_d3, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true_eq, Bool.and_eq_true] at h4
  obtain ⟨⟨⟨⟨r2, r4⟩, r8⟩, r16⟩, r32⟩ := h4
  have h1mat : matrix6ToBit (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) = ![1, 2, 4, 8, 16, 32] := by
    decide
  have hm_eq : m = matrix6ToBit (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) := by
    rw [h1mat]; ext i; fin_cases i
    · exact congrArg Fin.val ((bitVec6Mul_pow2 m 0).symm.trans hf1)
    · exact congrArg Fin.val ((bitVec6Mul_pow2 m 1).symm.trans r2)
    · exact congrArg Fin.val ((bitVec6Mul_pow2 m 2).symm.trans r4)
    · exact congrArg Fin.val ((bitVec6Mul_pow2 m 3).symm.trans r8)
    · exact congrArg Fin.val ((bitVec6Mul_pow2 m 4).symm.trans r16)
    · exact congrArg Fin.val ((bitVec6Mul_pow2 m 5).symm.trans r32)
  exact Matrix.GeneralLinearGroup.ext fun i j ↦
    congrFun (congrFun (matrix6ToBit_injective hm_eq) i) j

/-- The stabilizer in $\mathrm{GL}(6, 2)$ of `singerDezaGraph1` equals `singerK`. -/
theorem stabilizerGL_singerDezaGraph1 : stabilizerGL singerDezaGraph1 = singerK := by
  refine le_antisymm (fun g hg ↦ ?_) (fun k hk ↦ ?_)
  · let X0 := lineVertex (ZMod 2) e0Vec6_ne_zero
    obtain ⟨k, hk, hkx⟩ := singerK_point_transitive (mapVertex (rowEquiv g) X0) X0
    have hk_stab : k ∈ stabilizerGL singerDezaGraph1 := by
      rw [mem_stabilizerGL_iff, singerDezaGraph1_eq_singerKOrbit]
      exact map_singerK_singerKOrbit 2 hk
    have hgk_stab : g * k ∈ stabilizerGL singerDezaGraph1 := mul_mem hg hk_stab
    have hfix : mapVertex (rowEquiv (g * k)) X0 = X0 := by
      have hmul : mapVertex (rowEquiv (g * k)) X0 =
          mapVertex (rowEquiv k) (mapVertex (rowEquiv g) X0) :=
        Subtype.ext (by ext z; simp [coe_mapVertex])
      rw [hmul, hkx]
    have h1 := eq_one_of_stabilizerGL_deza1_fix_e0 hgk_stab hfix
    have hinv : g = k⁻¹ := eq_inv_of_mul_eq_one_left h1
    rw [hinv]; exact inv_mem hk
  · rw [mem_stabilizerGL_iff, singerDezaGraph1_eq_singerKOrbit]
    exact map_singerK_singerKOrbit 2 hk

/-- The projective stabilizer in $\mathrm{PGL}(6, 2)$ of `singerDezaGraph1` equals `singerKPGL`. -/
theorem stabilizerPGL_singerDezaGraph1 : stabilizerPGL singerDezaGraph1 = singerKPGL := by
  rw [stabilizerPGL_def, stabilizerGL_singerDezaGraph1, ← singerKPGL_def]

/-- The projective stabilizer of `singerDezaGraph1` has order $63$. -/
theorem natCard_stabilizerPGL_singerDezaGraph1 :
    Nat.card (stabilizerPGL singerDezaGraph1) = 63 := by
  rw [stabilizerPGL_singerDezaGraph1, natCard_singerKPGL]

/-- `singerDezaGraph1` is not projectively equivalent to `splitCayleyGraph` ($63 \ne 12096$). -/
theorem not_projEquiv_singerDezaGraph1_splitCayleyGraph :
    ¬ ProjEquiv singerDezaGraph1 splitCayleyGraph := fun h ↦ by
  obtain ⟨φ⟩ := ProjEquiv.stabilizerGL_nonempty_mulEquiv h
  have hcard : Nat.card (stabilizerGL singerDezaGraph1) =
      Nat.card (stabilizerGL splitCayleyGraph) := Nat.card_congr φ.toEquiv
  rw [stabilizerGL_singerDezaGraph1, natCard_singerK,
    natCard_stabilizerGL_splitCayleyGraph] at hcard
  omega

/-- For every positive integer $t \ge 1$ and every $6t$-dimensional $\mathbb{F}_2$-vector space
$W$, there exists a non-strongly-regular $(6t, 2, 1, 0; 2)$ $q$-Deza graph on $W$. -/
theorem exists_isQDeza_six_mul_two_one_zero {t : ℕ} (ht : 1 ≤ t) {W : Type*}
    [AddCommGroup W] [Module (ZMod 2) W] (hW : Module.finrank (ZMod 2) W = 6 * t) :
    ∃ E : Set (Submodule (ZMod 2) W), IsQDeza E 2 1 0 ∧ ∀ lam mu, ¬ IsSRG E 2 lam mu := by
  have : FiniteDimensional (ZMod 2) W :=
    Module.finite_of_finrank_pos (by rw [hW]; omega)
  rcases eq_or_lt_of_le ht with rfl | ht2
  · have hdim : Module.finrank (ZMod 2) (Fin 6 → ZMod 2) = Module.finrank (ZMod 2) W := by
      simpa [Module.finrank_fin_fun] using hW.symm
    let e : (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] W := LinearEquiv.ofFinrankEq (Fin 6 → ZMod 2) W hdim
    let E : Set (Submodule (ZMod 2) W) := (Submodule.map e.toLinearMap) '' singerDezaGraph1
    have hpe : ProjEquiv singerDezaGraph1 E := projEquiv_iff.mpr ⟨e, rfl⟩
    exact ⟨E, isQDeza_singerDezaGraph1.map e rfl, fun lam mu hsrg ↦
      not_isSRG_singerDezaGraph1 lam mu (hpe.isSRG_iff.mpr hsrg)⟩
  · obtain ⟨E', hdeza, _, hnsrg⟩ := exists_isQDeza_mul_of_isQDeza isQDeza_singerDezaGraph1
      (by simp) ht2 (by simpa [Module.finrank_fin_fun] using hW)
    exact ⟨E', hdeza, hnsrg not_isSRG_singerDezaGraph1⟩

end StabilizerAndCorollary

end Papers.arxiv_2405_13230
