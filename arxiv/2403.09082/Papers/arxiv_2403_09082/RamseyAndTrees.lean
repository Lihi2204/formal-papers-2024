module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruonan Li, Ruhui Lu, Xueli Su, Shenggui
   Zhang, "The absence of monochromatic triangle implies various properly colored spanning
   trees", arXiv:2403.09082 (v3), https://arxiv.org/abs/2403.09082, DOI:
   https://doi.org/10.1016/j.disc.2026.115131. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09082.Defs
import PaperLib.Combinatorics.SimpleGraph.TreeGluing

/-!
# Ramsey Bounds, All Properly Colored Trees, and Spanning Tree Subdivisions

Formalization of Section 4 Part 1 and Theorem 1 from Ruonan
Li, Ruhui Lu, Xueli Su, and Shenggui Zhang, *"The absence of monochromatic triangle implies
various properly colored spanning trees"* (`arXiv:2403.09082v3`).

## Main declarations

- `exists_rainbow_star_of_monoTriangleFree`: every mono-`C₃`-free `K_n` with `n ≥ (k + 1)!`
  contains a rainbow `k`-star (`k ≥ 1`), for arbitrary color palettes.
- `prop_gr` and `exists_rainbow_star_of_constraintRamsey_lt`: factorial upper
  bound `g(S_k, C_3) < (k + 1)!` and arbitrary-palette threshold extraction.
- `lem_all_pc_tree`: every mono-`C₃`-free `K_n` with `n ≥ (k + 2)!`
  contains a properly colored copy of every `k`-edge tree (`k ≥ 1`).
- `thm_subdivision_of_tree` (`\label{Thm:subdivision of tree}`, repaired with `1 ≤ k`) and
  `thm_subdivision_of_tree_copy`: every mono-`C₃`-free `K_n` with `n ≥ (k + 2)!` contains a
  properly colored spanning subdivision of any `k`-edge tree `T₀` (`k ≥ 1`).
- `thm_subdivision_of_tree_zero_counterexample` and `not_thm_subdivision_of_tree_zero`:
  Case-1 erratum at `k = 0` showing why `1 ≤ k` is required in Theorem 1.
- `spanningTreeSubdivisionConjecture_le_one` and
  `spanningTreeSubdivisionConjecture_of_edgeSet_ncard_le_one`: verification of `Conjecture 1`
  (`SpanningTreeSubdivisionConjecture`) for `T₀` with at most one edge via
  `thm_subdivision_of_tree_copy`.

## Source correspondence

- `main-submit.tex` (`arXiv:2403.09082v3`): lines 90–97 and
  384–407.

## Formalization Notes

- `Thm:subdivision of tree` (`main-submit.tex:90-92`): requires `1 ≤ k`; for `k = 0` (`T₀ = K₁`),
  no tree on `n ≥ 2` vertices is a subdivision of `K₁`
  (`thm_subdivision_of_tree_zero_counterexample`).
-/

public section

namespace Papers.arxiv_2403_09082

open SimpleGraph Finset

section RainbowStarsAndPropGr

private lemma mem_edgeSet_starGraph_iff {r : ℕ} {e : Sym2 (Fin (r + 1))} :
    e ∈ (starGraph (0 : Fin (r + 1))).edgeSet ↔ ∃ i : Fin r, e = s(0, i.succ) := by
  induction e using Sym2.ind with | _ a b =>
  simp only [mem_edgeSet, starGraph_adj]
  constructor
  · rintro ⟨hne, rfl | rfl⟩
    · refine Fin.cases (fun h ↦ (h rfl).elim) (fun i _ ↦ ⟨i, rfl⟩) b hne
    · refine Fin.cases (fun h ↦ (h rfl).elim) (fun i _ ↦ ⟨i, Sym2.eq_swap⟩) a hne.symm
  · rintro ⟨i, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(Fin.succ_ne_zero i).symm, Or.inl rfl⟩
    · exact ⟨Fin.succ_ne_zero i, Or.inr rfl⟩

private lemma starGraph_edge_succ_inj {r : ℕ} {i₁ i₂ : Fin r}
    (h : (s(0, i₁.succ) : Sym2 (Fin (r + 1))) = s(0, i₂.succ)) : i₁ = i₂ := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Fin.succ_inj.mp h2
  · exact absurd h1.symm (Fin.succ_ne_zero i₂)

private lemma fin_cases_injective {V : Type*} {n : ℕ} {x₀ : V} {h : Fin n → V}
    (hx₀ : ∀ i, x₀ ≠ h i) (hh : Function.Injective h) :
    Function.Injective (Fin.cases x₀ h) := by
  intro a b hab
  induction a using Fin.cases with
  | zero => induction b using Fin.cases with
    | zero => rfl
    | succ j => exact absurd hab (hx₀ j)
  | succ i => induction b using Fin.cases with
    | zero => exact absurd hab.symm (hx₀ i)
    | succ j => exact congrArg Fin.succ (hh hab)

private theorem hasRainbowCopy_starGraph_of_le_colorDegree {V K : Type*} [Finite V]
    (C : TopEdgeLabeling V K) (v : V) {r : ℕ} (hr : r ≤ C.colorDegree v) :
    C.HasRainbowCopy (starGraph (0 : Fin (r + 1))) := by
  classical
  have hfin := C.finite_incidentColorSet_of_finite v
  have hcard₀ : r ≤ hfin.toFinset.card := by
    rw [EdgeLabeling.colorDegree_def, ← hfin.coe_toFinset, Set.ncard_coe_finset] at hr
    exact hr
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard₀
  let e : Fin r ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
  have hw_ex (i : Fin r) : ∃ w : V, ∃ h : v ≠ w, C.get v w h = (e i).1 :=
    (hfin.mem_toFinset).mp (hS_sub (e i).2)
  let w : Fin r → V := fun i ↦ (hw_ex i).choose
  have hw_ne (i : Fin r) : v ≠ w i := (hw_ex i).choose_spec.1
  have hw_col (i : Fin r) : C.get v (w i) (hw_ne i) = (e i).1 := (hw_ex i).choose_spec.2
  have hw_inj : Function.Injective w := fun i₁ i₂ hEq ↦
    e.injective (Subtype.ext (by rw [← hw_col i₁, ← hw_col i₂]; congr 1))
  let g : Fin (r + 1) → V := Fin.cases v w
  have hg_inj : Function.Injective g := fin_cases_injective hw_ne hw_inj
  let f : Copy (starGraph (0 : Fin (r + 1))) ⊤ :=
    { toHom := ⟨g, fun hadj ↦ hg_inj.ne hadj.ne⟩, injective' := hg_inj }
  refine ⟨f, Copy.isRainbow_iff_forall_ne.mpr fun e₁ e₂ he₁ he₂ hne heq ↦ ?_⟩
  obtain ⟨i₁, rfl⟩ := mem_edgeSet_starGraph_iff.mp he₁
  obtain ⟨i₂, rfl⟩ := mem_edgeSet_starGraph_iff.mp he₂
  have hc₁ : C ⟨Sym2.map f s(0, i₁.succ), f.toHom.map_mem_edgeSet he₁⟩ = (e i₁).1 := hw_col i₁
  have hc₂ : C ⟨Sym2.map f s(0, i₂.succ), f.toHom.map_mem_edgeSet he₂⟩ = (e i₂).1 := hw_col i₂
  rw [hc₁, hc₂] at heq
  exact hne (by rw [e.injective (Subtype.ext heq)])

/-- **Factorial bound for rainbow stars in mono-`C₃`-free complete graphs**
(`main-submit.tex:384-390`): for `k ≥ 1`, any mono-`C₃`-free edge coloring
`C` of `K_V` with `|V| ≥ (k + 1)!` contains a rainbow `k`-star `S_k`, for any color palette `K`.
-/
theorem exists_rainbow_star_of_monoTriangleFree (k : ℕ) (hk : 1 ≤ k) {V : Type*} [Fintype V]
    (hn : (k + 1).factorial ≤ Fintype.card V) {K : Type*} (C : TopEdgeLabeling V K)
    (hC : IsMonoTriangleFree C) :
    C.HasRainbowCopy (starGraph (0 : Fin (k + 1))) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m generalizing V with
  | zero =>
    have h2 : 2 ≤ Fintype.card V := le_trans (by decide) hn
    obtain ⟨v₀, v₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    let g : Fin 2 → V := ![v₀, v₁]
    have hg_inj : Function.Injective g := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [g]
    refine ⟨⟨⟨g, fun h ↦ hg_inj.ne h.ne⟩, hg_inj⟩, Copy.isRainbow_iff_forall_ne.mpr ?_⟩
    intro e₁ e₂ he₁ he₂ hne_e
    obtain ⟨i₁, rfl⟩ := mem_edgeSet_starGraph_iff.mp he₁
    obtain ⟨i₂, rfl⟩ := mem_edgeSet_starGraph_iff.mp he₂
    exact (hne_e (by rw [Subsingleton.elim i₁ i₂])).elim
  | succ m ih =>
    have hm1 : (m + 1 + 1).factorial ≤ Fintype.card V :=
      (Nat.factorial_le (by omega)).trans hn
    obtain ⟨f, _⟩ := ih C hC hm1
    let v : V := f 0
    by_cases hdeg : m + 2 ≤ C.colorDegree v
    · exact hasRainbowCopy_starGraph_of_le_colorDegree C v hdeg
    · have hfin := C.finite_incidentColorSet v
      let I : Finset K := hfin.toFinset
      have hI_eq : I.card = C.colorDegree v := by
        rw [EdgeLabeling.colorDegree_def, ← Set.ncard_coe_finset, hfin.coe_toFinset]
      have hI_card : I.card ≤ m + 1 := by omega
      let Wc (c : K) : Finset V :=
        (Finset.univ.erase v).filter fun x ↦ ∃ h : v ≠ x, C.get v x h = c
      have hcov : Finset.univ.erase v = I.biUnion Wc := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, Wc,
          Finset.mem_filter]
        exact ⟨fun hx ↦ ⟨C.get v x hx.symm, hfin.mem_toFinset.mpr ⟨x, hx.symm, rfl⟩,
          hx, hx.symm, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
      have hsum_ge : (Finset.univ.erase v).card ≤ ∑ c ∈ I, (Wc c).card :=
        hcov ▸ Finset.card_biUnion_le
      have herase : (m + 3).factorial - 1 ≤ (Finset.univ.erase v).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
        have h3 : (m + 3).factorial ≤ Fintype.card V := hn
        omega
      have hsum_lt : ∑ _c ∈ I, ((m + 2).factorial - 1) < ∑ c ∈ I, (Wc c).card := by
        rw [Finset.sum_const, smul_eq_mul]
        have h1 : I.card * ((m + 2).factorial - 1) ≤ (m + 1) * (m + 2).factorial :=
          (Nat.mul_le_mul_right _ hI_card).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        have h3 : (m + 3).factorial = (m + 3) * (m + 2).factorial := Nat.factorial_succ (m + 2)
        have hfac_pos : 1 ≤ (m + 2).factorial := Nat.factorial_pos (m + 2)
        have h4 : (m + 1) * (m + 2).factorial + 1 < (m + 3) * (m + 2).factorial := by nlinarith
        omega
      obtain ⟨c, -, hc_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
      have hW_card : (m + 1 + 1).factorial ≤ Fintype.card (Wc c) := by
        rw [Fintype.card_coe, show m + 1 + 1 = m + 2 from rfl]; omega
      let emb : Wc c ↪ V := Function.Embedding.subtype (· ∈ Wc c)
      let CW : TopEdgeLabeling (Wc c) K := C.pullback emb
      have hCW : IsMonoTriangleFree CW :=
        hC.pullback ⟨⟨emb, fun h ↦ emb.injective.ne h⟩, emb.injective⟩
      obtain ⟨f', hf'_rain⟩ := ih CW hCW hW_card
      let u : V := (f' 0).1
      have hvu_ne : v ≠ u := (Finset.mem_filter.mp (f' 0).2).2.1
      have hvu_col : C.get v u hvu_ne = c := (Finset.mem_filter.mp (f' 0).2).2.2
      let sub : Fin (m + 1) → V := fun i ↦ (f' i.succ).1
      have hvs_ne (i : Fin (m + 1)) : v ≠ sub i := (Finset.mem_filter.mp (f' i.succ).2).2.1
      have hus_ne (i : Fin (m + 1)) : u ≠ sub i := fun heq ↦
        (Fin.succ_ne_zero i).symm (f'.injective (Subtype.ext heq))
      have hsub_inj : Function.Injective sub := fun _ _ h ↦
        Fin.succ_inj.mp (f'.injective (Subtype.ext h))
      let tail : Fin (m + 2) → V := Fin.cases v sub
      let g : Fin (m + 3) → V := Fin.cases u tail
      have hg_inj : Function.Injective g :=
        fin_cases_injective (Fin.cases hvu_ne.symm hus_ne) (fin_cases_injective hvs_ne hsub_inj)
      let f_out : Copy (starGraph (0 : Fin (m + 3))) ⊤ :=
        { toHom := ⟨g, fun h ↦ hg_inj.ne h.ne⟩, injective' := hg_inj }
      refine ⟨f_out, Copy.isRainbow_iff_forall_ne.mpr fun e₁ e₂ he₁ he₂ hne_e heq ↦ ?_⟩
      obtain ⟨j₁, rfl⟩ := mem_edgeSet_starGraph_iff.mp he₁
      obtain ⟨j₂, rfl⟩ := mem_edgeSet_starGraph_iff.mp he₂
      have hj_ne : j₁ ≠ j₂ := fun h ↦ hne_e (by rw [h])
      have hcol_ne_c (i : Fin (m + 1)) : C.get u (sub i) (hus_ne i) ≠ c := by
        have hvs_col : C.get v (sub i) (hvs_ne i) = c := (Finset.mem_filter.mp (f' i.succ).2).2.2
        have htri := hC.ne_third (u := u) (v := v) (w := sub i) hvu_ne.symm (hvs_ne i)
          (hus_ne i).symm ((EdgeLabeling.get_comm (C := C) u v hvu_ne).symm.trans
            (hvu_col.trans hvs_col.symm))
        rw [← EdgeLabeling.get_comm (C := C) u v hvu_ne, hvu_col,
          EdgeLabeling.get_comm (C := C) u (sub i) (hus_ne i).symm] at htri
        exact htri.symm
      induction j₁ using Fin.cases <;> induction j₂ using Fin.cases
      · exact (hj_ne rfl).elim
      · rename_i i₂
        exact hcol_ne_c i₂ (by
          change C.get u v hvu_ne.symm = _ at heq
          rw [EdgeLabeling.get_comm, hvu_col] at heq; exact heq.symm)
      · rename_i i₁
        exact hcol_ne_c i₁ (by
          change _ = C.get u v hvu_ne.symm at heq
          rw [EdgeLabeling.get_comm, hvu_col] at heq; exact heq)
      · rename_i i₁ i₂
        exact Copy.isRainbow_iff_forall_ne.mp hf'_rain
          (mem_edgeSet_starGraph_iff.mpr ⟨i₁, rfl⟩)
          (mem_edgeSet_starGraph_iff.mpr ⟨i₂, rfl⟩)
          (fun h ↦ hj_ne (congrArg Fin.succ (starGraph_edge_succ_inj h))) heq

private def grSet (k : ℕ) : Set ℕ :=
  {N : ℕ | ∃ (K : Type) (C : TopEdgeLabeling (Fin N) K),
    IsMonoTriangleFree C ∧ ¬ C.HasRainbowCopy (starGraph (0 : Fin (k + 1)))}

private lemma zero_mem_grSet (k : ℕ) : 0 ∈ grSet k := by
  let C0 : TopEdgeLabeling (Fin 0) Unit := fun _ ↦ ()
  refine ⟨Unit, C0, ?_, ?_⟩
  · rw [isMonoTriangleFree_iff, EdgeLabeling.hasMonoCopy_iff_exists_copy]
    rintro ⟨_, f, _⟩; exact Fin.elim0 (f 0)
  · rintro ⟨f, _⟩; exact Fin.elim0 (f 0)

private lemma grSet_lt_factorial {k : ℕ} (hk : 1 ≤ k) {N : ℕ} (hN : N ∈ grSet k) :
    N < (k + 1).factorial := by
  obtain ⟨K, C, hC, hno⟩ := hN
  by_contra hge
  exact hno (exists_rainbow_star_of_monoTriangleFree k hk
    (by rw [Fintype.card_fin]; omega) C hC)

private lemma grSet_bddAbove (k : ℕ) : BddAbove (grSet k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, fun N ⟨K, C, _, hno⟩ ↦ ?_⟩
    by_contra hpos
    apply hno
    let f : Copy (starGraph (0 : Fin 1)) (⊤ : SimpleGraph (Fin N)) :=
      { toHom := ⟨fun _ ↦ ⟨0, by omega⟩, fun h ↦ absurd (Subsingleton.elim _ _) h.ne⟩
        injective' := fun _ _ _ ↦ Subsingleton.elim _ _ }
    exact ⟨f, Copy.isRainbow_iff_forall_ne.mpr fun _ _ he₁ ↦
      Fin.elim0 (mem_edgeSet_starGraph_iff.mp he₁).choose⟩
  · exact ⟨(k + 1).factorial - 1, fun N hN ↦ Nat.le_sub_one_of_lt (grSet_lt_factorial hk hN)⟩

/-- **Proposition 1**: for every `k ≥ 1`, the constraint Ramsey number
satisfies `g(S_k, C_3) < (k + 1)!`. -/
theorem prop_gr (k : ℕ) (hk : 1 ≤ k) :
    constraintRamseyStarTriangle k < (k + 1).factorial := by
  rw [constraintRamseyStarTriangle_def]
  change sSup (grSet k) < (k + 1).factorial
  have hle : sSup (grSet k) ≤ (k + 1).factorial - 1 :=
    csSup_le ⟨0, zero_mem_grSet k⟩ fun N hN ↦ Nat.le_sub_one_of_lt (grSet_lt_factorial hk hN)
  have hpos : 0 < (k + 1).factorial := Nat.factorial_pos (k + 1)
  omega

/-- Threshold extraction for `constraintRamseyStarTriangle`: for any `k : ℕ`, finite vertex type
`V` with `constraintRamseyStarTriangle k < Fintype.card V`, and arbitrary color palette `K`, any
mono-`C₃`-free edge coloring of `K_V` contains a rainbow `k`-star `S_k`. -/
theorem exists_rainbow_star_of_constraintRamsey_lt {k : ℕ} {V : Type*} [Fintype V] {K : Type*}
    (C : TopEdgeLabeling V K) (hC : IsMonoTriangleFree C)
    (hlt : constraintRamseyStarTriangle k < Fintype.card V) :
    C.HasRainbowCopy (starGraph (0 : Fin (k + 1))) := by
  classical
  let N := Fintype.card V
  let gEmb : Fin N ↪ V := (Fintype.equivFin V).symm.toEmbedding
  let C₁ : TopEdgeLabeling (Fin N) K := C.pullback gEmb
  have hC₁ : IsMonoTriangleFree C₁ :=
    hC.pullback ⟨⟨gEmb, fun h ↦ gEmb.injective.ne h⟩, gEmb.injective⟩
  let E := (⊤ : SimpleGraph (Fin N)).edgeSet
  let colMap : E → Finset E := fun ed ↦ Finset.univ.filter fun ed' : E ↦ C₁ ed' = C₁ ed
  have hiff (ed₁ ed₂ : E) : colMap ed₁ = colMap ed₂ ↔ C₁ ed₁ = C₁ ed₂ := by
    refine ⟨fun h ↦ ?_, fun h ↦ by ext x; simp [colMap, h]⟩
    have hm : ed₁ ∈ colMap ed₁ := by simp [colMap]
    rw [h] at hm
    exact (Finset.mem_filter.mp hm).2
  let C₂ : TopEdgeLabeling (Fin N) (Finset E) := colMap
  have hC₂ : IsMonoTriangleFree C₂ := by
    rw [isMonoTriangleFree_top_iff] at hC₁ ⊢
    intro u v w huv hvw hwu h1 h2
    exact hC₁ huv hvw hwu ((hiff _ _).mp h1) ((hiff _ _).mp h2)
  have hnot : N ∉ grSet k := by
    intro hmem
    have hle : N ≤ constraintRamseyStarTriangle k := by
      rw [constraintRamseyStarTriangle_def]; exact le_csSup (grSet_bddAbove k) hmem
    omega
  have hrain₂ : C₂.HasRainbowCopy (starGraph (0 : Fin (k + 1))) := by
    by_contra hno; exact hnot ⟨Finset E, C₂, hC₂, hno⟩
  obtain ⟨f, hf⟩ := hrain₂
  let f' : Copy (starGraph (0 : Fin (k + 1))) ⊤ :=
    { toHom := ⟨gEmb ∘ f, fun h ↦ (gEmb.injective.comp f.injective).ne h.ne⟩
      injective' := gEmb.injective.comp f.injective }
  refine ⟨f', Copy.isRainbow_iff_forall_ne.mpr fun e₁ e₂ he₁ he₂ hne heq ↦
    Copy.isRainbow_iff_forall_ne.mp hf he₁ he₂ hne ((hiff _ _).mpr ?_)⟩
  change C ⟨Sym2.map gEmb (Sym2.map f e₁), _⟩ = C ⟨Sym2.map gEmb (Sym2.map f e₂), _⟩
  simpa [f', Sym2.map_map] using heq

end RainbowStarsAndPropGr

section ProperlyColoredTrees

/-- **Lemma 8**: for every `k ≥ 1`, every mono-`C₃`-free complete
graph `K_V` with `|V| ≥ (k + 2)!` contains a properly colored copy of every `k`-edge tree `T`. -/
theorem lem_all_pc_tree (k : ℕ) (hk : 1 ≤ k) {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (hcard_edges : T.edgeSet.ncard = k) {V : Type*} [Fintype V]
    (hn : (k + 2).factorial ≤ Fintype.card V) {K : Type*} (C : TopEdgeLabeling V K)
    (hC : IsMonoTriangleFree C) :
    HasProperlyColoredCopy C T := by
  classical
  let : Fintype W := Fintype.ofFinite W
  suffices h : ∀ (m : ℕ) {W : Type _} [Fintype W] {T : SimpleGraph W},
      T.IsTree → T.edgeSet.ncard = m + 1 →
      ∀ {V : Type _} [Fintype V], (m + 1 + 2).factorial ≤ Fintype.card V →
      ∀ (C : TopEdgeLabeling V K), IsMonoTriangleFree C → HasProperlyColoredCopy C T by
    exact h (k - 1) hT (by omega) (by rw [Nat.sub_add_cancel hk]; exact hn) C hC
  intro m
  induction m with
  | zero =>
    intro W _ T hT hcard_edges V _ hn C hC
    have hW2 : Fintype.card W = 2 := by
      have h := hT.ncard_edgeSet_add_one; rw [Nat.card_eq_fintype_card, hcard_edges] at h; omega
    have hV2 : 2 ≤ Fintype.card V := le_trans (by decide) hn
    obtain ⟨v₀, v₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    let eW : W ≃ Fin 2 := Fintype.equivFinOfCardEq hW2
    let g : W → V := fun w ↦ ![v₀, v₁] (eW w)
    have hg_inj : Function.Injective g := by
      intro a b hab; apply eW.injective
      generalize h1 : eW a = x1 at *; generalize h2 : eW b = x2 at *
      fin_cases x1 <;> fin_cases x2 <;> simp_all [g]
    rw [hasProperlyColoredCopy_iff]
    refine ⟨⟨⟨g, fun h ↦ hg_inj.ne h.ne⟩, hg_inj⟩, ?_⟩
    rw [copyIsProperlyColored_iff]
    intro e₁ e₂ hadj; exfalso
    have h2e : 2 ≤ T.edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff.mpr ⟨e₁, e₂, T.lineGraph.ne_of_adj hadj⟩
    omega
  | succ m ih =>
    intro W _ T hT hcard_edges V _ hn C hC
    let k : ℕ := m + 2
    have hW_card : Fintype.card W = k + 1 := by
      have h := hT.ncard_edgeSet_add_one; rw [Nat.card_eq_fintype_card, hcard_edges] at h; omega
    have hW_nt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, -, -, hx_deg, -⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨y, hxy, hy_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hx_deg
    let V₀ : Finset V := Finset.univ.filter fun v ↦ C.colorDegree v ≤ k - 1
    let V₁ : Finset V := Finset.univ.filter fun v ↦ k ≤ C.colorDegree v
    have hpart : V₀.card + V₁.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v h0 h1 ↦ by
        simp only [V₀, V₁, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1; omega),
        show V₀ ∪ V₁ = Finset.univ from Finset.eq_univ_iff_forall.mpr fun v ↦ by
          simp only [V₀, V₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [k]; omega, Finset.card_univ]
    have hV₀_lt : V₀.card < (k + 1).factorial := by
      by_contra hle
      have hle' : (k + 1).factorial ≤ Fintype.card V₀ := by rw [Fintype.card_coe]; omega
      let emb₀ : V₀ ↪ V := Function.Embedding.subtype (· ∈ V₀)
      let C₀ : TopEdgeLabeling V₀ K := C.pullback emb₀
      have hC₀ : IsMonoTriangleFree C₀ :=
        hC.pullback ⟨⟨emb₀, fun h ↦ emb₀.injective.ne h⟩, emb₀.injective⟩
      obtain ⟨f₀, hf₀_rain⟩ := exists_rainbow_star_of_monoTriangleFree k (by omega) hle' C₀ hC₀
      let v₀ : V₀ := f₀ 0
      let colFn : Fin k → K := fun i ↦ C.get v₀.1 (f₀ i.succ).1
        (emb₀.injective.ne (f₀.injective.ne (Fin.succ_ne_zero i).symm))
      have hcols_inj : Function.Injective colFn := fun i₁ i₂ hEq ↦ by
        by_contra hi
        exact Copy.isRainbow_iff_forall_ne.mp hf₀_rain
          (mem_edgeSet_starGraph_iff.mpr ⟨i₁, rfl⟩)
          (mem_edgeSet_starGraph_iff.mpr ⟨i₂, rfl⟩)
          (fun h ↦ hi (starGraph_edge_succ_inj h)) hEq
      have hcols_sub :
          ((Finset.univ.image colFn : Finset K) : Set K) ⊆ C.incidentColorSet v₀.1 := by
        rintro c hc
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
        exact ⟨(f₀ i.succ).1, _, rfl⟩
      have hk_deg : k ≤ C.colorDegree v₀.1 := by
        rw [EdgeLabeling.colorDegree_def]
        calc k = (Finset.univ.image colFn).card := by
              rw [Finset.card_image_of_injective _ hcols_inj, Finset.card_fin]
          _ ≤ (C.incidentColorSet v₀.1).ncard := by
              rw [← Set.ncard_coe_finset]
              exact Set.ncard_le_ncard hcols_sub (C.finite_incidentColorSet v₀.1)
      have hv₀_le : C.colorDegree v₀.1 ≤ k - 1 := (Finset.mem_filter.mp v₀.2).2
      omega
    have hV₁_card : (m + 1 + 2).factorial ≤ Fintype.card V₁ := by
      have hfac_ge : 2 * (k + 1).factorial ≤ (k + 2).factorial := by
        rw [Nat.factorial_succ (k + 1)]; exact Nat.mul_le_mul_right _ (by omega)
      rw [Fintype.card_coe, show m + 1 + 2 = k + 1 from rfl]
      rw [show (m + 1 + 1 + 2).factorial = (k + 2).factorial from rfl] at hn; omega
    let S_W : Set W := ({x} : Set W)ᶜ
    let T' : SimpleGraph S_W := T.induce S_W
    have hT' : T'.IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hx_deg, hT.isAcyclic.induce S_W⟩
    have hcard_S_W : Fintype.card S_W = k := by
      have heq : Fintype.card S_W = Fintype.card {w : W // ¬ w = x} :=
        Fintype.card_congr (Equiv.refl _)
      rw [heq, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hW_card]; omega
    have hcard_T' : T'.edgeSet.ncard = m + 1 := by
      have h := hT'.ncard_edgeSet_add_one; rw [Nat.card_eq_fintype_card, hcard_S_W] at h; omega
    let emb₁ : V₁ ↪ V := Function.Embedding.subtype (· ∈ V₁)
    let C₁ : TopEdgeLabeling V₁ K := C.pullback emb₁
    have hC₁ : IsMonoTriangleFree C₁ :=
      hC.pullback ⟨⟨emb₁, fun h ↦ emb₁.injective.ne h⟩, emb₁.injective⟩
    obtain ⟨φ, hφ_pc⟩ := hasProperlyColoredCopy_iff.mp (ih hT' hcard_T' hV₁_card C₁ hC₁)
    let y' : S_W := ⟨y, hxy.ne.symm⟩
    let vy : V := (φ y').1
    have hvy_deg : k ≤ C.colorDegree vy := (Finset.mem_filter.mp (φ y').2).2
    let im : Finset V := Finset.univ.image fun w : S_W ↦ (φ w).1
    have him_card : im.card = k := by
      dsimp [im]
      rw [Finset.card_image_of_injective (f := fun w : S_W ↦ (φ w).1) _
        (fun a b h ↦ φ.injective (Subtype.ext h)), Finset.card_univ, hcard_S_W]
    let im_other : Finset V := im.erase vy
    have him_other_card : im_other.card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ y')), him_card]
    let usedCols : Finset K := im_other.attach.image fun z ↦
      C.get vy z.1 (Finset.ne_of_mem_erase z.2).symm
    have hused_card : usedCols.card ≤ k - 1 :=
      Finset.card_image_le.trans (by rw [Finset.card_attach, him_other_card])
    have hfin_vy := C.finite_incidentColorSet vy
    have hinc_card : k ≤ hfin_vy.toFinset.card := by
      rw [EdgeLabeling.colorDegree_def, ← hfin_vy.coe_toFinset, Set.ncard_coe_finset] at hvy_deg
      exact hvy_deg
    obtain ⟨c₀, hc₀_inc, hc₀_notin⟩ : ∃ c ∈ hfin_vy.toFinset, c ∉ usedCols := by
      by_contra hsub; push Not at hsub; have := Finset.card_le_card hsub; omega
    obtain ⟨x', hxy'_ne, hc₀_eq⟩ := hfin_vy.mem_toFinset.mp hc₀_inc
    have hx'_notin : x' ∉ im := by
      intro hx'
      by_cases hxyeq : x' = vy
      · exact hxy'_ne hxyeq.symm
      · exact hc₀_notin (Finset.mem_image.mpr ⟨⟨x', Finset.mem_erase.mpr ⟨hxyeq, hx'⟩⟩,
          Finset.mem_attach _ _, hc₀_eq⟩)
    let ψ_fun : W → V := fun w ↦ if hw : w = x then x' else (φ ⟨w, hw⟩).1
    have hψ_inj : Function.Injective ψ_fun := by
      intro w₁ w₂ hEq
      by_cases h1 : w₁ = x <;> by_cases h2 : w₂ = x
      · exact h1.trans h2.symm
      · simp only [ψ_fun, h1, ↓reduceDIte, h2] at hEq
        exact absurd (hEq ▸ Finset.mem_image_of_mem (fun w : S_W ↦ (φ w).1)
          (Finset.mem_univ (⟨w₂, h2⟩ : S_W))) hx'_notin
      · simp only [ψ_fun, h1, ↓reduceDIte, h2] at hEq
        exact absurd (hEq.symm ▸ Finset.mem_image_of_mem (fun w : S_W ↦ (φ w).1)
          (Finset.mem_univ (⟨w₁, h1⟩ : S_W))) hx'_notin
      · simp only [ψ_fun, h1, ↓reduceDIte, h2] at hEq
        exact congrArg Subtype.val (φ.injective (Subtype.ext hEq))
    rw [hasProperlyColoredCopy_iff]
    refine ⟨⟨⟨ψ_fun, fun h ↦ hψ_inj.ne h.ne⟩, hψ_inj⟩, ?_⟩
    rw [copyIsProperlyColored_iff, isProperEdgeColoring_iff_forall_adj]
    have hnot_x : ∀ (w : W) (hw : w ≠ x) (hyw : T.Adj y w) (h1 : ψ_fun y ≠ ψ_fun w)
        (h2 : ψ_fun y ≠ ψ_fun x),
        C.get (ψ_fun y) (ψ_fun w) h1 ≠ C.get (ψ_fun y) (ψ_fun x) h2 := by
      intro w hw hyw h1 h2 hc
      have hw_mem : ψ_fun w ∈ im_other := Finset.mem_erase.mpr
        ⟨fun h ↦ hyw.ne.symm (hψ_inj (by simpa [ψ_fun, hxy.ne.symm, vy, y'] using h)), by
          simp only [ψ_fun, hw, ↓reduceDIte]
          exact Finset.mem_image_of_mem (fun w : S_W ↦ (φ w).1)
            (Finset.mem_univ (⟨w, hw⟩ : S_W))⟩
      apply hc₀_notin
      refine Finset.mem_image.mpr ⟨⟨ψ_fun w, hw_mem⟩, Finset.mem_attach _ _, ?_⟩
      have hψy : ψ_fun y = vy := by simp [ψ_fun, hxy.ne.symm, vy, y']
      have hψx : ψ_fun x = x' := by simp [ψ_fun]
      have hc' : C.get vy (ψ_fun w) (Finset.ne_of_mem_erase hw_mem).symm =
          C.get vy x' hxy'_ne := by convert hc using 2 <;> simp [hψy, hψx]
      rw [hc', hc₀_eq]
    intro v w₁ w₂ hv₁ hv₂ hcol
    by_cases hv : v = x
    · subst hv; exact (hy_uniq w₁ hv₁).trans (hy_uniq w₂ hv₂).symm
    · by_cases hw1 : w₁ = x <;> by_cases hw2 : w₂ = x
      · exact hw1.trans hw2.symm
      · exfalso; subst hw1; obtain rfl := hy_uniq v hv₁.symm
        exact hnot_x w₂ hw2 hv₂ _ _ hcol.symm
      · exfalso; subst hw2; obtain rfl := hy_uniq v hv₂.symm
        exact hnot_x w₁ hw1 hv₁ _ _ hcol
      · rw [copyIsProperlyColored_iff, isProperEdgeColoring_iff_forall_adj] at hφ_pc
        have hc' : C.get (ψ_fun v) (ψ_fun w₁) (hψ_inj.ne hv₁.ne) =
            C.get (ψ_fun v) (ψ_fun w₂) (hψ_inj.ne hv₂.ne) := hcol
        exact congrArg Subtype.val (hφ_pc ⟨v, hv⟩ ⟨w₁, hw1⟩ ⟨w₂, hw2⟩ hv₁ hv₂ (by
          change C.get (φ ⟨v, hv⟩).1 (φ ⟨w₁, hw1⟩).1 _ =
            C.get (φ ⟨v, hv⟩).1 (φ ⟨w₂, hw2⟩).1 _
          convert hc' using 2 <;> simp [ψ_fun, hv, hw1, hw2]))

end ProperlyColoredTrees

section TreeSubdivisions

private def valHom {V : Type*} {S : Finset V} (T : SimpleGraph S) :
    T →g (⊤ : SimpleGraph V) where
  toFun := Subtype.val
  map_rel' h := Subtype.coe_ne_coe.mpr h.ne

private lemma mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V} {u v a b : V}
    (w : G.Walk u v) (h : s(a, b) ∈ w.edges) : a ∈ w.support ∧ b ∈ w.support := by
  induction w with
  | nil => simp at h
  | @cons p q r _ tail ih =>
    simp only [Walk.edges_cons, List.mem_cons] at h
    rcases h with he | he
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Walk.start_mem_support _, by simp [Walk.start_mem_support]⟩
      · exact ⟨by simp [Walk.start_mem_support], Walk.start_mem_support _⟩
    · exact ⟨by simp [(ih he).1], by simp [(ih he).2]⟩

private lemma not_strictly_interior_of_degree_one {W V : Type*} {T₀ : SimpleGraph W}
    {T₁ : SimpleGraph V} {f : W → V} (P : ∀ ⦃u v : W⦄, T₀.Adj u v → T₁.Walk (f u) (f v))
    (hpath : ∀ ⦃u v : W⦄ (h : T₀.Adj u v), (P h).IsPath)
    {x : V} [Fintype (T₁.neighborSet x)] (hx : T₁.degree x = 1)
    {a b : W} (h : T₀.Adj a b) (hx_supp : x ∈ (P h).support) :
    x = f a ∨ x = f b := by
  classical
  by_contra hneither
  push Not at hneither
  obtain ⟨p₁, p₂, -, -, happ⟩ := (hpath h).mem_support_iff_exists_append.mp hx_supp
  have hp₁_nil : ¬ p₁.Nil := Walk.not_nil_of_ne (Ne.symm hneither.1)
  have hp₂_nil : ¬ p₂.Nil := Walk.not_nil_of_ne hneither.2
  obtain ⟨_, _, hy_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
  have heq : p₁.penultimate = p₂.snd :=
    (hy_uniq _ (p₁.adj_penultimate hp₁_nil).symm).trans (hy_uniq _ (p₂.adj_snd hp₂_nil)).symm
  have hnodup : (P h).support.Nodup := (hpath h).support_nodup
  rw [happ, Walk.support_append] at hnodup
  exact (List.nodup_append.mp hnodup).2.2 _ (p₁.getVert_mem_support (p₁.length - 1)) _
    (p₂.snd_mem_tail_support hp₂_nil) heq

private lemma isSubdivisionOf_adjoinLeaf_of_degree_one {W S : Type*} [Finite W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) (hk : 1 ≤ T₀.edgeSet.ncard)
    {T₁ : SimpleGraph S} (hsub : IsSubdivisionOf T₀ T₁)
    {x : S} [Fintype (T₁.neighborSet x)] (hx : T₁.degree x = 1) :
    IsSubdivisionOf T₀ (T₁.adjoinLeaf x) := by
  classical
  let : Fintype W := Fintype.ofFinite W
  rw [isSubdivisionOf_iff] at hsub ⊢
  obtain ⟨f, hf, P, hsymm, hpath, havoid, hdisj, hcov, hedge⟩ := hsub
  obtain ⟨w₀, hfw₀⟩ : ∃ w₀ : W, f w₀ = x := by
    rcases hcov x with hw | ⟨a, b, hab, hx_supp⟩
    · exact hw
    · rcases not_strictly_interior_of_degree_one P hpath hx hab hx_supp with rfl | rfl
      exacts [⟨a, rfl⟩, ⟨b, rfl⟩]
  have hW2 : 2 ≤ Fintype.card W := by
    have h := hT₀.ncard_edgeSet_add_one; rw [Nat.card_eq_fintype_card] at h; omega
  obtain ⟨w₁, hw01⟩ : ∃ w₁, T₀.Adj w₀ w₁ := by
    have hpos : 0 < (T₀.neighborFinset w₀).card := by
      rw [T₀.card_neighborFinset_eq_degree]; exact hT₀.one_le_degree hW2 w₀
    obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hpos
    exact ⟨w₁, (mem_neighborFinset T₀ w₀ w₁).mp hw₁⟩
  have hsnd_mem : ∀ {u v : S} (q : T₁.Walk u v), q.snd ∈ q.support := fun q ↦ by cases q <;> simp
  have hw0_uniq : ∀ w : W, T₀.Adj w₀ w → w = w₁ := by
    intro w hw; by_contra hne
    have hne_e : (s(w₀, w) : Sym2 W) ≠ s(w₀, w₁) := by
      intro heq; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne h2
      · exact hw01.ne h1
    have hadj1 : T₁.Adj x (P hw).snd := hfw₀ ▸ (P hw).adj_snd (Walk.not_nil_of_ne (hf.ne hw.ne))
    have hadj2 : T₁.Adj x (P hw01).snd :=
      hfw₀ ▸ (P hw01).adj_snd (Walk.not_nil_of_ne (hf.ne hw01.ne))
    obtain ⟨_, _, hy_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
    have hsnd_eq : (P hw).snd = (P hw01).snd := (hy_uniq _ hadj1).trans (hy_uniq _ hadj2).symm
    obtain ⟨hL, hR⟩ := hdisj hw hw01 hne_e _ (hsnd_mem (P hw)) (hsnd_eq ▸ hsnd_mem (P hw01))
    have hfx : f w₀ ≠ (P hw).snd := hfw₀.symm ▸ hadj1.ne
    rcases hL with h1 | h1
    · exact absurd h1 hfx.symm
    · exact hR.elim (absurd · hfx.symm) fun h2 ↦ hne (hf (h1.symm.trans h2))
  have hw0_edge_eq : ∀ {a b : W}, T₀.Adj a b → (a = w₀ ∨ b = w₀) → s(a, b) = s(w₀, w₁) := by
    rintro a b hab (rfl | rfl)
    · rw [hw0_uniq b hab]
    · rw [Sym2.eq_swap, hw0_uniq a hab.symm]
  have hx_edge_only : ∀ {a b : W} (hab : T₀.Adj a b), x ∈ (P hab).support → a = w₀ ∨ b = w₀ := by
    intro a b hab hs
    rcases not_strictly_interior_of_degree_one P hpath hx hab hs with h1 | h2
    · exact Or.inl (hf (h1.symm.trans hfw₀.symm))
    · exact Or.inr (hf (h2.symm.trans hfw₀.symm))
  let someHom : T₁ →g T₁.adjoinLeaf x :=
    ⟨Option.some, fun h ↦ (attachLeaf_adj_some_some T₁ x _ _).mpr h⟩
  have hsome_inj : Function.Injective someHom := Option.some_injective _
  let f' : W → Option S := fun w ↦ if w = w₀ then none else some (f w)
  have hf'_inj : Function.Injective f' := fun a b hab ↦ by
    by_cases ha : a = w₀ <;> by_cases hb : b = w₀ <;>
      simp only [f', ha, hb, ↓reduceIte, reduceCtorEq, Option.some.injEq] at hab
    · exact ha.trans hb.symm
    · exact hf hab
  let hnx : (T₁.adjoinLeaf x).Adj none (some x) := (attachLeaf_adj_none_some T₁ x x).mpr rfl
  let hxn : (T₁.adjoinLeaf x).Adj (some x) none := hnx.symm
  let P' : ∀ ⦃a b : W⦄, T₀.Adj a b → (T₁.adjoinLeaf x).Walk (f' a) (f' b) := fun a b hab ↦
    if ha : a = w₀ then
      have hb : b ≠ w₀ := fun h ↦ hab.ne (ha.trans h.symm)
      (Walk.cons hnx (((P hab).map someHom).copy (by simp [someHom, ha, hfw₀]) rfl)).copy
        (by simp [f', ha]) (by simp [someHom, f', hb])
    else if hb : b = w₀ then
      (((P hab).map someHom).copy rfl (by simp [someHom, hb, hfw₀]) |>.concat hxn).copy
        (by simp [someHom, f', ha]) (by simp [f', hb])
    else ((P hab).map someHom).copy (by simp [someHom, f', ha]) (by simp [someHom, f', hb])
  have hsome_mem_iff : ∀ {a b : W} (hab : T₀.Adj a b) {z₀ : S},
      some z₀ ∈ (P' hab).support ↔ z₀ ∈ (P hab).support := by
    intro a b hab z₀; dsimp [P']; split_ifs with ha hb <;> simp [someHom]
  refine ⟨f', hf'_inj, P', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab; dsimp [P']
    by_cases ha : a = w₀
    · have hb : b ≠ w₀ := fun h ↦ hab.ne (ha.trans h.symm)
      rw [dite_eq_left ha, dite_eq_right hb, dite_eq_left ha]; subst ha
      have hsr : (((P hab).map someHom).copy (u' := some x)
            (by simp [someHom, hfw₀]) rfl).reverse =
          ((P hab.symm).map someHom).copy (v' := some x) rfl (by simp [someHom, hfw₀]) := by
        rw [Walk.reverse_copy, Walk.reverse_map, ← hsymm hab]
      rw [Walk.reverse_copy, Walk.reverse_cons, hsr]; rfl
    · by_cases hb : b = w₀
      · rw [dite_eq_left hb, dite_eq_right ha, dite_eq_left hb]; subst hb
        have hsr : (((P hab).map someHom).copy (v' := some x) rfl
              (by simp [someHom, hfw₀])).reverse =
            ((P hab.symm).map someHom).copy (u' := some x) (by simp [someHom, hfw₀]) rfl := by
          rw [Walk.reverse_copy, Walk.reverse_map, ← hsymm hab]
        rw [Walk.reverse_copy, Walk.reverse_concat, hsr]
      · rw [dite_eq_right hb, dite_eq_right ha, dite_eq_right ha, dite_eq_right hb,
          Walk.reverse_copy, Walk.reverse_map, ← hsymm hab]
  · intro a b hab; dsimp [P']; split_ifs with ha hb
    · rw [Walk.isPath_copy]
      refine Walk.IsPath.cons (by rw [Walk.isPath_copy]; exact (hpath hab).map hsome_inj) ?_
      simp only [Walk.support_copy, Walk.support_map, List.mem_map, not_exists, not_and]
      intro _ _ h; cases h
    · rw [Walk.isPath_copy]
      refine Walk.IsPath.concat (by rw [Walk.isPath_copy]; exact (hpath hab).map hsome_inj) ?_ hxn
      simp only [Walk.support_copy, Walk.support_map, List.mem_map, not_exists, not_and]
      intro _ _ h; cases h
    · rw [Walk.isPath_copy]; exact (hpath hab).map hsome_inj
  · intro a b hab w hw
    by_cases hw₀ : w = w₀
    · subst hw₀; dsimp [P'] at hw; split_ifs at hw with ha hb
      · exact Or.inl ha.symm
      · exact Or.inr hb.symm
      · simp only [f', ↓reduceIte, Walk.support_copy, Walk.support_map, List.mem_map] at hw
        obtain ⟨_, _, h⟩ := hw; cases h
    · exact havoid hab w
        ((hsome_mem_iff hab).mp (by simp only [f', hw₀, ↓reduceIte] at hw; exact hw))
  · intro a₁ b₁ a₂ b₂ h₁ h₂ hne z hz₁ hz₂
    have hnone_mem : ∀ {a b : W} (hab : T₀.Adj a b),
        none ∈ (P' hab).support → a = w₀ ∨ b = w₀ := by
      intro a b hab hn; dsimp [P'] at hn; split_ifs at hn with ha hb
      · exact Or.inl ha
      · exact Or.inr hb
      · simp only [Walk.support_copy, Walk.support_map, List.mem_map] at hn
        obtain ⟨_, _, h⟩ := hn; cases h
    rcases z with _ | z₀
    · exact absurd ((hw0_edge_eq h₁ (hnone_mem h₁ hz₁)).trans
        (hw0_edge_eq h₂ (hnone_mem h₂ hz₂)).symm) hne
    · have hz₀₁ := (hsome_mem_iff h₁).mp hz₁; have hz₀₂ := (hsome_mem_iff h₂).mp hz₂
      obtain ⟨hL, hR⟩ := hdisj h₁ h₂ hne z₀ hz₀₁ hz₀₂
      have hz₀_ne_x : z₀ ≠ x := fun hzx ↦ hne ((hw0_edge_eq h₁ (hx_edge_only h₁
        (hzx ▸ hz₀₁))).trans (hw0_edge_eq h₂ (hx_edge_only h₂ (hzx ▸ hz₀₂))).symm)
      have hconv : ∀ {w : W}, z₀ = f w → some z₀ = f' w := fun {w} hw ↦ by
        have hnw : w ≠ w₀ := by rintro rfl; exact hz₀_ne_x (hw.trans hfw₀)
        simp [f', hnw, hw]
      exact ⟨hL.imp hconv hconv, hR.imp hconv hconv⟩
  · intro z; rcases z with _ | z₀
    · exact Or.inl ⟨w₀, by simp [f']⟩
    · by_cases hzx : z₀ = x
      · subst hzx; refine Or.inr ⟨w₀, w₁, hw01, ?_⟩
        exact (hsome_mem_iff hw01).mpr (hfw₀ ▸ (P hw01).start_mem_support)
      · rcases hcov z₀ with ⟨w, hw⟩ | ⟨a, b, hab, hz_supp⟩
        · have hnw : w ≠ w₀ := fun h ↦ hzx (hw.symm.trans (h ▸ hfw₀))
          exact Or.inl ⟨w, by simp [f', hnw, hw]⟩
        · exact Or.inr ⟨a, b, hab, (hsome_mem_iff hab).mpr hz_supp⟩
  · intro p q hpq; rcases p with _ | p₀ <;> rcases q with _ | q₀
    · exact (attachLeaf_adj_none_none T₁ x hpq).elim
    · obtain rfl : q₀ = x := (attachLeaf_adj_none_some T₁ x q₀).mp hpq
      refine ⟨w₀, w₁, hw01, ?_⟩; dsimp [P']; rw [dite_eq_left (rfl : w₀ = w₀)]
      simp [Walk.edges_copy, someHom, hfw₀]
    · obtain rfl : p₀ = x := (attachLeaf_adj_some_none T₁ x p₀).mp hpq
      refine ⟨w₀, w₁, hw01, ?_⟩; dsimp [P']; rw [dite_eq_left (rfl : w₀ = w₀)]
      simp [Walk.edges_copy, Sym2.eq_swap, someHom, hfw₀]
    · obtain ⟨a, b, hab, he⟩ := hedge ((attachLeaf_adj_some_some T₁ x p₀ q₀).mp hpq)
      refine ⟨a, b, hab, ?_⟩; dsimp [P']; split_ifs with ha hb
      · simp only [Walk.edges_copy, Walk.edges_cons, Walk.edges_map, List.mem_cons,
          List.mem_map]; exact Or.inr ⟨s(p₀, q₀), he, rfl⟩
      · simp only [Walk.edges_copy, Walk.edges_concat, List.concat_eq_append, Walk.edges_map,
          List.mem_append, List.mem_map]; exact Or.inl ⟨s(p₀, q₀), he, rfl⟩
      · simp only [Walk.edges_copy, Walk.edges_map, List.mem_map]; exact ⟨s(p₀, q₀), he, rfl⟩

private lemma not_edge_mem_uniquePath_splitSide {S : Type*} {T₁ : SimpleGraph S}
    (hT₁ : T₁.IsTree) {u v : S} (huv : T₁.Adj u v) {z : S} (hz : z ∈ hT₁.splitSide u v) :
    s(u, v) ∉ (hT₁.uniquePath u z).edges := by
  intro he_mem
  have hv_supp := (mem_support_of_mem_edges _ he_mem).2
  have hnodup := (hT₁.uniquePath_isPath v z).support_nodup
  rw [← hT₁.uniquePath_append_of_mem_support hz, Walk.support_append] at hnodup
  have hv_tail : v ∈ (hT₁.uniquePath u z).support.tail := by
    cases hq : (hT₁.uniquePath u z).support with
    | nil => rw [hq] at hv_supp; simp at hv_supp
    | cons a l =>
      have ha : a = u := by
        have hp : (hT₁.uniquePath u z).support.head? = some u := by
          cases (hT₁.uniquePath u z) <;> simp
        rw [hq] at hp; exact Option.some.inj hp
      rw [hq, List.mem_cons] at hv_supp
      exact hv_supp.elim (fun h ↦ absurd (h ▸ ha) huv.ne.symm) (by simpa [hq] using ·)
  exact (List.nodup_append.mp hnodup).2.2 v (hT₁.uniquePath v u).start_mem_support v hv_tail rfl

private def liftAvoid {S : Type*} {T₁ : SimpleGraph S} (e₀ : Sym2 S) :
    ∀ {p q : S} (w : T₁.Walk p q), e₀ ∉ w.edges →
      (T₁.subdivideEdge e₀).Walk (Sum.inl p) (Sum.inl q)
  | _, _, .nil, _ => .nil
  | p, _, .cons (v := r) hadj tail, hw =>
    have hne : s(p, r) ≠ e₀ := fun h ↦ hw (h ▸ List.Mem.head _)
    .cons ((subdivideEdge_adj_inl_inl T₁ e₀ p r).mpr ⟨hadj, hne⟩)
      (liftAvoid e₀ tail (fun h ↦ hw (List.Mem.tail _ h)))

private lemma liftAvoid_congr {S : Type*} {T₁ : SimpleGraph S} (e₀ : Sym2 S)
    {p q : S} {w₁ w₂ : T₁.Walk p q} (heq : w₁ = w₂) (h₁ : e₀ ∉ w₁.edges) (h₂ : e₀ ∉ w₂.edges) :
    liftAvoid e₀ w₁ h₁ = liftAvoid e₀ w₂ h₂ := by
  subst heq; rfl

private lemma support_liftAvoid {S : Type*} {T₁ : SimpleGraph S} (e₀ : Sym2 S) :
    ∀ {p q : S} (w : T₁.Walk p q) (hw : e₀ ∉ w.edges),
      (liftAvoid e₀ w hw).support = w.support.map Sum.inl
  | _, _, .nil, _ => rfl
  | _, _, .cons _ tail, hw => by simp [liftAvoid, support_liftAvoid e₀ tail]

private lemma edges_liftAvoid {S : Type*} {T₁ : SimpleGraph S} (e₀ : Sym2 S) :
    ∀ {p q : S} (w : T₁.Walk p q) (hw : e₀ ∉ w.edges),
      (liftAvoid e₀ w hw).edges = w.edges.map (Sym2.map Sum.inl)
  | _, _, .nil, _ => rfl
  | _, _, .cons _ tail, hw => by simp [liftAvoid, edges_liftAvoid e₀ tail]

private lemma liftAvoid_concat {S : Type*} {T₁ : SimpleGraph S} (e₀ : Sym2 S) :
    ∀ {p q r : S} (w : T₁.Walk p q) (hadj : T₁.Adj q r) (hw : e₀ ∉ w.edges)
      (hne : s(q, r) ≠ e₀) (hwc : e₀ ∉ (w.concat hadj).edges),
      liftAvoid e₀ (w.concat hadj) hwc =
        (liftAvoid e₀ w hw).concat ((subdivideEdge_adj_inl_inl T₁ e₀ q r).mpr ⟨hadj, hne⟩)
  | _, _, _, .nil, _, _, _, _ => rfl
  | _, _, _, .cons _ tail, hadj, _, hne, _ =>
    congrArg (Walk.cons _) (liftAvoid_concat e₀ tail hadj _ hne _)

private lemma liftAvoid_reverse {S : Type*} {T₁ : SimpleGraph S} (e₀ : Sym2 S) :
    ∀ {p q : S} (w : T₁.Walk p q) (hw : e₀ ∉ w.edges),
      (liftAvoid e₀ w hw).reverse = liftAvoid e₀ w.reverse (by simpa using hw)
  | _, _, .nil, _ => rfl
  | p, _, .cons (v := r) hadj tail, hw => by
    have ht : e₀ ∉ tail.edges := fun h ↦ hw (List.Mem.tail _ h)
    have hne : s(r, p) ≠ e₀ := by rw [Sym2.eq_swap]; exact fun h ↦ hw (h ▸ List.Mem.head _)
    have hwc : e₀ ∉ (tail.reverse.concat hadj.symm).edges := by
      simpa [Walk.edges_concat, hne.symm] using ht
    calc (liftAvoid e₀ (.cons hadj tail) hw).reverse
        = (liftAvoid e₀ tail ht).reverse.concat
            ((subdivideEdge_adj_inl_inl T₁ e₀ r p).mpr ⟨hadj.symm, hne⟩) := by
              rw [liftAvoid, Walk.reverse_cons]; rfl
      _ = (liftAvoid e₀ tail.reverse (by simpa using ht)).concat
            ((subdivideEdge_adj_inl_inl T₁ e₀ r p).mpr ⟨hadj.symm, hne⟩) := by
              rw [liftAvoid_reverse e₀ tail ht]
      _ = liftAvoid e₀ (tail.reverse.concat hadj.symm) hwc :=
            (liftAvoid_concat e₀ tail.reverse hadj.symm _ hne hwc).symm
      _ = liftAvoid e₀ (Walk.cons hadj tail).reverse
            (by rw [Walk.edges_reverse, List.mem_reverse]; exact hw) :=
            liftAvoid_congr e₀ (Walk.reverse_cons hadj tail).symm hwc _

private lemma isTree_subdivideEdge {S : Type*} [Finite S] {T₁ : SimpleGraph S} (hT₁ : T₁.IsTree)
    {x y : S} (hxy : T₁.Adj x y) : (T₁.subdivideEdge s(x, y)).IsTree := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let e₀ : Sym2 S := s(x, y)
  let T₂ := T₁.subdivideEdge e₀
  have hreach_inl : ∀ {u v : S} (w : T₁.Walk u v), e₀ ∉ w.edges →
      T₂.Reachable (Sum.inl u) (Sum.inl v) := fun w hw ↦ ⟨liftAvoid e₀ w hw⟩
  have hconn : T₂.Connected := by
    refine (connected_iff _).mpr ⟨?_, ⟨Sum.inr ()⟩⟩
    have hreach_root : ∀ z : S ⊕ Unit, T₂.Reachable (Sum.inr ()) z := by
      intro z; rcases z with z₀ | ⟨⟩
      · by_cases hz : z₀ ∈ hT₁.splitSide x y
        · exact ((subdivideEdge_adj_inr_inl T₁ e₀ () x).mpr
            (Sym2.mem_mk_left x y)).reachable.trans
            (hreach_inl (hT₁.uniquePath x z₀) (not_edge_mem_uniquePath_splitSide hT₁ hxy hz))
        · have hz' : z₀ ∈ hT₁.splitSide y x := by rwa [← hT₁.compl_splitSide hxy]
          have hnot_r : e₀ ∉ (hT₁.uniquePath y z₀).edges := by
            rw [show e₀ = s(y, x) from Sym2.eq_swap]
            exact not_edge_mem_uniquePath_splitSide hT₁ hxy.symm hz'
          exact ((subdivideEdge_adj_inr_inl T₁ e₀ () y).mpr
            (Sym2.mem_mk_right x y)).reachable.trans (hreach_inl (hT₁.uniquePath y z₀) hnot_r)
      · exact Reachable.rfl
    exact fun a b ↦ (hreach_root a).symm.trans (hreach_root b)
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  let gMap : Option T₁.edgeSet → Sym2 (S ⊕ Unit)
    | none => s(Sum.inl x, Sum.inr ())
    | some e => if e.1 = e₀ then s(Sum.inl y, Sum.inr ()) else Sym2.map Sum.inl e.1
  have hno_inl_inr : ∀ (e : Sym2 S) (z : S), Sym2.map Sum.inl e ≠ s(Sum.inl z, Sum.inr ()) := by
    intro e z he; induction e using Sym2.ind with | _ u v =>
    change s(Sum.inl u, Sum.inl v) = s(Sum.inl z, Sum.inr ()) at he
    rw [Sym2.eq_iff] at he; rcases he with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
  have hcard_eq : (Finset.univ : Finset (Option T₁.edgeSet)).card = T₂.edgeFinset.card := by
    refine Finset.card_bij (fun a _ ↦ gMap a) (fun a _ ↦ ?_) (fun a₁ _ a₂ _ hEq ↦ ?_)
      (fun b hb ↦ ?_)
    · rcases a with _ | ⟨e, he⟩
      · simp [gMap, T₂, e₀]
      · dsimp [gMap]; split_ifs with h
        · simp [T₂, e₀]
        · induction e using Sym2.ind with | _ u v =>
          change s(Sum.inl u, Sum.inl v) ∈ T₂.edgeFinset
          rw [mem_edgeFinset, mem_edgeSet, subdivideEdge_adj_inl_inl]; exact ⟨he, h⟩
    · rcases a₁ with _ | ⟨e₁, he₁⟩ <;> rcases a₂ with _ | ⟨e₂, he₂⟩
      · rfl
      · dsimp [gMap] at hEq; split_ifs at hEq with h2
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd (Sum.inl.inj h) hxy.ne
          · cases h
        · exact absurd hEq.symm (hno_inl_inr e₂ x)
      · dsimp [gMap] at hEq; split_ifs at hEq with h1
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd (Sum.inl.inj h).symm hxy.ne
          · cases h
        · exact absurd hEq (hno_inl_inr e₁ x)
      · dsimp [gMap] at hEq; split_ifs at hEq with h1 h2
        · exact congrArg some (Subtype.ext (h1.trans h2.symm))
        · exact absurd hEq.symm (hno_inl_inr e₂ y)
        · exact absurd hEq (hno_inl_inr e₁ y)
        · exact congrArg some (Subtype.ext (Sym2.map.injective Sum.inl_injective hEq))
    · induction b using Sym2.ind with | _ p q =>
      rw [mem_edgeFinset, mem_edgeSet] at hb
      rcases p with p₀ | ⟨⟩ <;> rcases q with q₀ | ⟨⟩
      · obtain ⟨hpq, hne⟩ := (subdivideEdge_adj_inl_inl T₁ e₀ p₀ q₀).mp hb
        exact ⟨some ⟨s(p₀, q₀), hpq⟩, Finset.mem_univ _, by simp [gMap, hne]⟩
      · rcases Sym2.mem_iff.mp ((subdivideEdge_adj_inl_inr T₁ e₀ p₀ ()).mp hb) with rfl | rfl
        · exact ⟨none, Finset.mem_univ _, rfl⟩
        · exact ⟨some ⟨e₀, hxy⟩, Finset.mem_univ _, by simp [gMap]⟩
      · rcases Sym2.mem_iff.mp ((subdivideEdge_adj_inr_inl T₁ e₀ () q₀).mp hb) with rfl | rfl
        · exact ⟨none, Finset.mem_univ _, Sym2.eq_swap⟩
        · exact ⟨some ⟨e₀, hxy⟩, Finset.mem_univ _, by simp [gMap, Sym2.eq_swap]⟩
      · exact ((subdivideEdge_adj_inr_inr T₁ e₀ () ()) hb).elim
  have hT₂ : Nat.card T₂.edgeSet = T₁.edgeSet.ncard + 1 := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, ← hcard_eq, Finset.card_univ,
      Fintype.card_option, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hT₁_nc : T₁.edgeSet.ncard + 1 = Fintype.card S := by
    simpa [Nat.card_eq_fintype_card] using hT₁.ncard_edgeSet_add_one
  rw [hT₂, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit]; omega

private def subdivWalk {S : Type*} [DecidableEq S] {T₁ : SimpleGraph S} (e₀ : Sym2 S) :
    ∀ {p q : S} (w : T₁.Walk p q), e₀ ∈ w.edges → w.edges.Nodup →
      (T₁.subdivideEdge e₀).Walk (Sum.inl p) (Sum.inl q)
  | _, _, .nil, hmem, _ => False.elim (by simp at hmem)
  | p, q, .cons (v := r) hadj tail, hmem, hnodup =>
    if he : s(p, r) = e₀ then
      have hnot : e₀ ∉ tail.edges := by
        rw [Walk.edges_cons, List.nodup_cons] at hnodup; exact he ▸ hnodup.1
      Walk.cons ((subdivideEdge_adj_inl_inr T₁ e₀ p ()).mpr (he ▸ Sym2.mem_mk_left p r))
        (Walk.cons ((subdivideEdge_adj_inr_inl T₁ e₀ () r).mpr (he ▸ Sym2.mem_mk_right p r))
          (liftAvoid e₀ tail hnot))
    else
      Walk.cons ((subdivideEdge_adj_inl_inl T₁ e₀ p r).mpr ⟨hadj, he⟩)
        (subdivWalk e₀ tail ((List.mem_cons.mp (Walk.edges_cons _ _ ▸ hmem)).resolve_left
          (Ne.symm he)) (List.nodup_cons.mp (Walk.edges_cons _ _ ▸ hnodup)).2)

private lemma mem_support_subdivWalk_inl {S : Type*} [DecidableEq S] {T₁ : SimpleGraph S}
    (e₀ : Sym2 S) :
    ∀ {p q : S} (w : T₁.Walk p q) (hmem : e₀ ∈ w.edges) (hnodup : w.edges.Nodup) (z : S),
      Sum.inl z ∈ (subdivWalk e₀ w hmem hnodup).support ↔ z ∈ w.support
  | _, _, .nil, hmem, _, _ => False.elim (by simp at hmem)
  | p, q, .cons (v := r) hadj tail, hmem, hnodup, z => by
    dsimp [subdivWalk]; split_ifs with he
    · simp [support_liftAvoid]
    · simp only [Walk.support_cons, List.mem_cons, Sum.inl.injEq]
      rw [mem_support_subdivWalk_inl e₀ tail _ _ z]

private lemma inr_mem_support_subdivWalk {S : Type*} [DecidableEq S] {T₁ : SimpleGraph S}
    (e₀ : Sym2 S) :
    ∀ {p q : S} (w : T₁.Walk p q) (hmem : e₀ ∈ w.edges) (hnodup : w.edges.Nodup),
      Sum.inr () ∈ (subdivWalk e₀ w hmem hnodup).support
  | _, _, .nil, hmem, _ => False.elim (by simp at hmem)
  | p, q, .cons (v := r) hadj tail, hmem, hnodup => by
    dsimp [subdivWalk]; split_ifs with he <;> simp [inr_mem_support_subdivWalk]

private lemma subdivWalk_isPath {S : Type*} [DecidableEq S] {T₁ : SimpleGraph S} (e₀ : Sym2 S) :
    ∀ {p q : S} (w : T₁.Walk p q) (hmem : e₀ ∈ w.edges) (hnodup : w.edges.Nodup),
      w.IsPath → (subdivWalk e₀ w hmem hnodup).IsPath
  | _, _, .nil, hmem, _, _ => False.elim (by simp at hmem)
  | p, q, .cons (v := r) hadj tail, hmem, hnodup, hp => by
    obtain ⟨hp_tail, hp_not⟩ := (Walk.cons_isPath_iff hadj tail).mp hp
    dsimp [subdivWalk]; split_ifs with he
    · rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons]
      refine List.nodup_cons.mpr ⟨by simpa [support_liftAvoid] using hp_not,
        List.nodup_cons.mpr ⟨by simp [support_liftAvoid], ?_⟩⟩
      simpa [support_liftAvoid] using hp_tail.support_nodup.map Sum.inl_injective
    · exact (Walk.cons_isPath_iff _ _).mpr ⟨subdivWalk_isPath e₀ tail _ _ hp_tail,
        by rw [mem_support_subdivWalk_inl]; exact hp_not⟩

private lemma mem_edges_subdivWalk_inl_inl {S : Type*} [DecidableEq S] {T₁ : SimpleGraph S}
    (e₀ : Sym2 S) :
    ∀ {p q : S} (w : T₁.Walk p q) (hmem : e₀ ∈ w.edges) (hnodup : w.edges.Nodup) (a b : S),
      s(Sum.inl a, Sum.inl b) ∈ (subdivWalk e₀ w hmem hnodup).edges ↔
        s(a, b) ∈ w.edges ∧ s(a, b) ≠ e₀
  | _, _, .nil, hmem, _, _, _ => False.elim (by simp at hmem)
  | p, q, .cons (v := r) hadj tail, hmem, hnodup, a, b => by
    dsimp [subdivWalk]; split_ifs with he
    · simp only [Walk.edges_cons, edges_liftAvoid, List.mem_cons, List.mem_map]
      constructor
      · rintro (h1 | h2 | ⟨e', he', heq⟩)
        · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
        · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
        · change Sym2.map Sum.inl e' = Sym2.map Sum.inl s(a, b) at heq
          have hinj := Sym2.map.injective Sum.inl_injective heq; subst hinj
          have hnot : e₀ ∉ tail.edges := he ▸ (List.nodup_cons.mp (Walk.edges_cons _ _ ▸ hnodup)).1
          exact ⟨Or.inr he', fun h' ↦ hnot (h' ▸ he')⟩
      · rintro ⟨(h1 | h2), hne⟩
        · exact absurd (h1.trans he) hne
        · exact Or.inr (Or.inr ⟨s(a, b), h2, rfl⟩)
    · simp only [Walk.edges_cons, List.mem_cons]
      rw [mem_edges_subdivWalk_inl_inl e₀ tail _ _ a b]
      constructor
      · rintro (h1 | ⟨h2, hne⟩)
        · have hinj : s(a, b) = s(p, r) := Sym2.map.injective Sum.inl_injective h1
          exact ⟨Or.inl hinj, fun heq ↦ he (hinj.symm.trans heq)⟩
        · exact ⟨Or.inr h2, hne⟩
      · rintro ⟨(h1 | h2), hne⟩
        · exact Or.inl (by change Sym2.map Sum.inl s(a, b) = Sym2.map Sum.inl s(p, r); rw [h1])
        · exact Or.inr ⟨h2, hne⟩

private lemma mem_edges_subdivWalk_inl_inr {S : Type*} [DecidableEq S] {T₁ : SimpleGraph S}
    (e₀ : Sym2 S) :
    ∀ {p q : S} (w : T₁.Walk p q) (hmem : e₀ ∈ w.edges) (hnodup : w.edges.Nodup) {a : S},
      a ∈ e₀ → s(Sum.inl a, Sum.inr ()) ∈ (subdivWalk e₀ w hmem hnodup).edges
  | _, _, .nil, hmem, _, _, _ => False.elim (by simp at hmem)
  | p, q, .cons (v := r) hadj tail, hmem, hnodup, a, ha => by
    dsimp [subdivWalk]; split_ifs with he
    · rw [← he, Sym2.mem_iff] at ha; simp only [Walk.edges_cons, List.mem_cons]
      rcases ha with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl Sym2.eq_swap)
    · simp only [Walk.edges_cons, List.mem_cons]
      exact Or.inr (mem_edges_subdivWalk_inl_inr e₀ tail _ _ ha)

private lemma isSubdivisionOf_subdivideEdge {W S : Type*} {T₀ : SimpleGraph W}
    {T₁ : SimpleGraph S} (hsub : IsSubdivisionOf T₀ T₁) {x y : S} (hxy : T₁.Adj x y) :
    IsSubdivisionOf T₀ (T₁.subdivideEdge s(x, y)) := by
  classical
  rw [isSubdivisionOf_iff] at hsub ⊢
  obtain ⟨f, hf, P, hsymm, hpath, havoid, hdisj, hcov, hedge⟩ := hsub
  obtain ⟨a₀, b₀, h₀, hmem₀⟩ := hedge hxy
  let e₀ : Sym2 S := s(x, y)
  have hedge_uniq : ∀ ⦃a b : W⦄ (hab : T₀.Adj a b),
      e₀ ∈ (P hab).edges → s(a, b) = s(a₀, b₀) := by
    intro a b hab hmem; by_contra hne
    obtain ⟨hxL, hxR⟩ := hdisj hab h₀ hne x
      (mem_support_of_mem_edges (P hab) hmem).1 (mem_support_of_mem_edges (P h₀) hmem₀).1
    obtain ⟨hyL, hyR⟩ := hdisj hab h₀ hne y
      (mem_support_of_mem_edges (P hab) hmem).2 (mem_support_of_mem_edges (P h₀) hmem₀).2
    have hpair : ∀ {u v : W},
        (x = f u ∨ x = f v) → (y = f u ∨ y = f v) → s(x, y) = s(f u, f v) := by
      rintro u v (rfl | rfl) (h | h)
      · exact absurd h hxy.ne.symm
      · rw [h]
      · rw [h, Sym2.eq_swap]
      · exact absurd h hxy.ne.symm
    exact hne (Sym2.map.injective hf ((hpair hxL hyL).symm.trans (hpair hxR hyR)))
  let T₂ := T₁.subdivideEdge e₀
  let f' : W → S ⊕ Unit := fun w ↦ Sum.inl (f w)
  let Q₀ : T₂.Walk (Sum.inl (f a₀)) (Sum.inl (f b₀)) :=
    subdivWalk e₀ (P h₀) hmem₀ (Walk.edges_nodup_of_support_nodup (hpath h₀).support_nodup)
  have hQ₀_path : Q₀.IsPath := subdivWalk_isPath e₀ (P h₀) hmem₀ _ (hpath h₀)
  have hb_of : ∀ {b : W}, s(a₀, b) = s(a₀, b₀) → b = b₀ := fun {b} hs ↦ by
    rw [Sym2.eq_iff] at hs; exact hs.elim (·.2) (fun h ↦ absurd h.1.symm h₀.ne.symm)
  let P' : ∀ ⦃a b : W⦄, T₀.Adj a b → T₂.Walk (f' a) (f' b) := fun a b hab ↦
    if hs : s(a, b) = s(a₀, b₀) then
      if ha : a = a₀ then Q₀.copy (by simp [f', ha]) (by simp [f', hb_of (ha ▸ hs)])
      else
        have ha' : a = b₀ := (Sym2.eq_iff.mp hs).elim (fun h ↦ absurd h.1 ha) (·.1)
        have hb' : b = a₀ := (Sym2.eq_iff.mp (ha' ▸ hs)).elim (fun h ↦ absurd h.1 h₀.ne.symm) (·.2)
        Q₀.reverse.copy (by simp [f', ha']) (by simp [f', hb'])
    else liftAvoid e₀ (P hab) (fun hmem ↦ hs (hedge_uniq hab hmem))
  have hinl_mem_iff : ∀ {a b : W} (hab : T₀.Adj a b) {z₀ : S},
      Sum.inl z₀ ∈ (P' hab).support ↔ z₀ ∈ (P hab).support := by
    intro a b hab z₀; dsimp [P']; split_ifs with hs ha
    · rw [Walk.support_copy, mem_support_subdivWalk_inl]; subst ha; obtain rfl := hb_of hs; rfl
    · rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse, mem_support_subdivWalk_inl]
      rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨rfl, rfl⟩
      · exact absurd h ha
      · rw [hsymm h₀, Walk.support_reverse, List.mem_reverse]
    · rw [support_liftAvoid, List.mem_map_of_injective Sum.inl_injective]
  refine ⟨f', Sum.inl_injective.comp hf, P', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab; dsimp [P']; have hsw : s(b, a) = s(a, b) := Sym2.eq_swap
    by_cases hs : s(a, b) = s(a₀, b₀)
    · have hs' : s(b, a) = s(a₀, b₀) := hsw.trans hs
      rw [dite_eq_left hs', dite_eq_left hs]
      by_cases ha : a = a₀
      · subst ha; have hb : b = b₀ := hb_of hs; subst hb
        rw [dite_eq_right h₀.ne.symm, dite_eq_left rfl]; simp
      · rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨rfl, rfl⟩
        · exact absurd h ha
        · rw [dite_eq_left rfl, dite_eq_right h₀.ne.symm]; simp
    · have hs' : s(b, a) ≠ s(a₀, b₀) := fun h ↦ hs (hsw.symm.trans h)
      rw [dite_eq_right hs', dite_eq_right hs]
      exact (liftAvoid_congr e₀ (hsymm hab) _ _).trans (liftAvoid_reverse e₀ (P hab) _).symm
  · intro a b hab; dsimp [P']; split_ifs with hs ha
    · rw [Walk.isPath_copy]; exact hQ₀_path
    · rw [Walk.isPath_copy]; exact hQ₀_path.reverse
    · rw [Walk.isPath_def, support_liftAvoid]; exact (hpath hab).support_nodup.map Sum.inl_injective
  · intro a b hab w hw; exact havoid hab w ((hinl_mem_iff hab).mp (by simpa [f'] using hw))
  · intro a₁ b₁ a₂ b₂ h₁ h₂ hne z hz₁ hz₂
    have hinr_only : ∀ {a b : W} (hab : T₀.Adj a b),
        Sum.inr () ∈ (P' hab).support → s(a, b) = s(a₀, b₀) := by
      intro a b hab hinr; dsimp [P'] at hinr; split_ifs at hinr with hs ha
      · exact hs
      · exact hs
      · rw [support_liftAvoid, List.mem_map] at hinr; obtain ⟨_, _, h⟩ := hinr; cases h
    rcases z with z₀ | ⟨⟩
    · obtain ⟨hL, hR⟩ := hdisj h₁ h₂ hne z₀ ((hinl_mem_iff h₁).mp hz₁) ((hinl_mem_iff h₂).mp hz₂)
      exact ⟨hL.imp (congrArg Sum.inl) (congrArg Sum.inl),
        hR.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩
    · exact False.elim (hne ((hinr_only h₁ hz₁).trans (hinr_only h₂ hz₂).symm))
  · intro z; rcases z with z₀ | ⟨⟩
    · rcases hcov z₀ with ⟨w, hw⟩ | ⟨a, b, hab, hz_supp⟩
      · exact Or.inl ⟨w, by simp [f', hw]⟩
      · exact Or.inr ⟨a, b, hab, (hinl_mem_iff hab).mpr hz_supp⟩
    · refine Or.inr ⟨a₀, b₀, h₀, ?_⟩; dsimp [P']; rw [dite_eq_left rfl, dite_eq_left rfl]
      exact inr_mem_support_subdivWalk e₀ (P h₀) hmem₀ _
  · intro p q hpq; rcases p with p₀ | ⟨⟩ <;> rcases q with q₀ | ⟨⟩
    · obtain ⟨hpq', hne_e⟩ := (subdivideEdge_adj_inl_inl T₁ e₀ p₀ q₀).mp hpq
      obtain ⟨a, b, hab, he⟩ := hedge hpq'; refine ⟨a, b, hab, ?_⟩; dsimp [P']
      split_ifs with hs ha
      · rw [Walk.edges_copy, mem_edges_subdivWalk_inl_inl]; subst ha; obtain rfl := hb_of hs
        exact ⟨he, hne_e⟩
      · rw [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse, mem_edges_subdivWalk_inl_inl]
        rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨rfl, rfl⟩
        · exact absurd h ha
        · exact ⟨by rwa [hsymm h₀, Walk.edges_reverse, List.mem_reverse] at he, hne_e⟩
      · rw [edges_liftAvoid, List.mem_map]; exact ⟨s(p₀, q₀), he, rfl⟩
    · refine ⟨a₀, b₀, h₀, ?_⟩; dsimp [P']; rw [dite_eq_left rfl, dite_eq_left rfl]
      exact mem_edges_subdivWalk_inl_inr e₀ (P h₀) hmem₀ _
        ((subdivideEdge_adj_inl_inr T₁ e₀ p₀ ()).mp hpq)
    · refine ⟨a₀, b₀, h₀, ?_⟩; dsimp [P']; rw [dite_eq_left rfl, dite_eq_left rfl]
      rw [Sym2.eq_swap (a := Sum.inr ())]
      exact mem_edges_subdivWalk_inl_inr e₀ (P h₀) hmem₀ _
        ((subdivideEdge_adj_inr_inl T₁ e₀ () q₀).mp hpq)
    · exact ((subdivideEdge_adj_inr_inr T₁ e₀ () ()) hpq).elim

private lemma splitSide_ncard_lt {S : Type*} [Finite S] {T₁ : SimpleGraph S} (hT₁ : T₁.IsTree)
    {x y z : S} (hxy : T₁.Adj x y) (hyz : T₁.Adj y z) (hzx : z ≠ x) :
    (hT₁.splitSide z y).ncard < (hT₁.splitSide y x).ncard := by
  have hsub : hT₁.splitSide z y ⊆ hT₁.splitSide y x := by
    intro w hz_supp
    have hx_not : x ∉ (hT₁.uniquePath y w).support := fun hx_supp ↦ hzx <|
      (hT₁.isAcyclic.eq_snd_of_adj_start (hT₁.uniquePath_isPath y w) hyz hz_supp).trans
        (hT₁.isAcyclic.eq_snd_of_adj_start (hT₁.uniquePath_isPath y w) hxy.symm hx_supp).symm
    have huniq := hT₁.uniquePath_eq_of_isPath
      ((Walk.cons_isPath_iff hxy (hT₁.uniquePath y w)).mpr ⟨hT₁.uniquePath_isPath y w, hx_not⟩)
    have hdist : T₁.dist x w = 1 + T₁.dist y w := by
      rw [← hT₁.uniquePath_length_eq_dist x w, ← huniq, Walk.length_cons,
        hT₁.uniquePath_length_eq_dist y w]; omega
    rw [hT₁.mem_splitSide_iff_dist_lt hxy.symm, T₁.dist_comm (u := w) (v := y),
      T₁.dist_comm (u := w) (v := x)]; omega
  refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩) (Set.toFinite _)
  exact hT₁.notMem_splitSide_of_adj hyz.symm (heq ▸ hT₁.self_mem_splitSide y x)

private lemma topGet_congr {V K : Type*} (C : TopEdgeLabeling V K) {a₁ b₁ a₂ b₂ : V}
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    C.get a₁ b₁ h₁ = C.get a₂ b₂ h₂ := by
  subst ha hb; rfl

private def pushGraph {A B : Type*} (G : SimpleGraph A) (e : A ≃ B) : SimpleGraph B where
  Adj a b := G.Adj (e.symm a) (e.symm b)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩

private def pushGraphIso {A B : Type*} (G : SimpleGraph A) (e : A ≃ B) : G ≃g pushGraph G e where
  toEquiv := e
  map_rel_iff' := by simp [pushGraph]

private lemma isProperEdgeColoring_pullback_of_iso {A B V K : Type*} {G : SimpleGraph A}
    {H : SimpleGraph B} (iso : G ≃g H) (C : TopEdgeLabeling V K) (f : G →g ⊤)
    (g : H →g ⊤) (hgf : ∀ a, g (iso a) = f a)
    (hpc : G.IsProperEdgeColoring (EdgeLabeling.pullback C f)) :
    H.IsProperEdgeColoring (EdgeLabeling.pullback C g) := by
  rw [isProperEdgeColoring_iff_forall_adj] at hpc ⊢
  intro v w₁ w₂ hv₁ hv₂ hcol
  obtain ⟨a, rfl⟩ := iso.surjective v
  obtain ⟨b₁, rfl⟩ := iso.surjective w₁
  obtain ⟨b₂, rfl⟩ := iso.surjective w₂
  have hc : C.get (g (iso a)) (g (iso b₁)) (g.map_adj hv₁) =
      C.get (g (iso a)) (g (iso b₂)) (g.map_adj hv₂) := hcol
  have hcol' : C.get (f a) (f b₁) (f.map_adj (iso.map_rel_iff.mp hv₁)) =
      C.get (f a) (f b₂) (f.map_adj (iso.map_rel_iff.mp hv₂)) :=
    (topGet_congr C _ _ (hgf a).symm (hgf b₁).symm).trans
      (hc.trans (topGet_congr C _ _ (hgf a) (hgf b₂)))
  exact congrArg iso (hpc a b₁ b₂ (iso.map_rel_iff.mp hv₁) (iso.map_rel_iff.mp hv₂) hcol')

private lemma isProperEdgeColoring_adjoinLeaf_insert {W V K : Type*} [Finite W] [DecidableEq V]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) (hk : 1 ≤ T₀.edgeSet.ncard)
    {C : TopEdgeLabeling V K} {S : Finset V} {u : V} (hu : u ∉ S)
    {T₁ : SimpleGraph S} (hT₁ : T₁.IsTree) (hsub : IsSubdivisionOf T₀ T₁)
    (hT₁_pc : T₁.IsProperEdgeColoring (EdgeLabeling.pullback C (valHom T₁)))
    {x y : S} [Fintype (T₁.neighborSet x)] (hx : T₁.degree x = 1) (hxy : T₁.Adj x y)
    (hne : C.get u x.1 (fun h ↦ hu (h ▸ x.2)) ≠ C.get x.1 y.1 (Subtype.coe_ne_coe.mpr hxy.ne)) :
    ∃ T₁' : SimpleGraph ↥(insert u S), T₁'.IsTree ∧ IsSubdivisionOf T₀ T₁' ∧
        T₁'.IsProperEdgeColoring (EdgeLabeling.pullback C (valHom T₁')) := by
  classical
  let eIso : Option S ≃ ↥(insert u S) :=
    { toFun := fun | none => ⟨u, Finset.mem_insert_self u S⟩
                   | some z => ⟨z.1, Finset.mem_insert_of_mem z.2⟩
      invFun := fun z ↦
        if hz : z.1 = u then none else some ⟨z.1, (Finset.mem_insert.mp z.2).resolve_left hz⟩
      left_inv := fun | none => by simp
                      | some z => by
                        dsimp; split_ifs with h
                        exacts [absurd h (fun h' ↦ hu (h' ▸ z.2)), rfl]
      right_inv := fun z ↦ by by_cases hz : z.1 = u <;> simp [hz, Subtype.ext_iff] }
  let T₁' := pushGraph (T₁.adjoinLeaf x) eIso
  let iso := pushGraphIso (T₁.adjoinLeaf x) eIso
  refine ⟨T₁', iso.isTree_iff.mp (isTree_attachLeaf hT₁ x),
    (Iso.isSubdivisionOf_iff iso).mp (isSubdivisionOf_adjoinLeaf_of_degree_one hT₀ hk hsub hx), ?_⟩
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ hv₁ hv₂ hcol
  rcases iso.surjective v, iso.surjective w₁, iso.surjective w₂ with
    ⟨⟨v', rfl⟩, ⟨w₁', rfl⟩, ⟨w₂', rfl⟩⟩
  have hv₁' := iso.map_rel_iff.mp hv₁; have hv₂' := iso.map_rel_iff.mp hv₂
  suffices h : w₁' = w₂' by rw [h]
  obtain ⟨_, _, hy_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
  cases v' with
  | none => cases w₁' with
    | none => exact (attachLeaf_adj_none_none T₁ x hv₁').elim
    | some a => cases w₂' with
      | none => exact (attachLeaf_adj_none_none T₁ x hv₂').elim
      | some b =>
        rw [(attachLeaf_adj_none_some T₁ x a).mp hv₁', (attachLeaf_adj_none_some T₁ x b).mp hv₂']
  | some v₀ =>
    have h_ns : ∀ (a : S) (h1 : T₁'.Adj (iso (some v₀)) (iso none))
        (h2 : T₁'.Adj (iso (some v₀)) (iso (some a))),
        C.get (valHom T₁' (iso (some v₀))) (valHom T₁' (iso none)) ((valHom T₁').map_adj h1) ≠
          C.get (valHom T₁' (iso (some v₀))) (valHom T₁' (iso (some a)))
            ((valHom T₁').map_adj h2) := by
      intro a h1 h2 hc
      have hvx : v₀ = x := (attachLeaf_adj_some_none T₁ x v₀).mp (iso.map_rel_iff.mp h1)
      have hay : a = y := (hy_uniq a ((attachLeaf_adj_some_some T₁ x x a).mp
        (hvx ▸ iso.map_rel_iff.mp h2))).trans (hy_uniq y hxy).symm
      have hc' : C.get x.1 u (fun (h : x.1 = u) ↦ hu (h ▸ x.2)) =
          C.get x.1 y.1 (Subtype.coe_ne_coe.mpr hxy.ne) :=
        (topGet_congr C _ _ (congrArg Subtype.val hvx) rfl).symm.trans
          (hc.trans (topGet_congr C _ _ (congrArg Subtype.val hvx) (congrArg Subtype.val hay)))
      rw [EdgeLabeling.get_comm] at hc'; exact hne hc'
    cases w₁' with
    | none => cases w₂' with
      | none => rfl
      | some b => exact False.elim (h_ns b hv₁ hv₂ hcol)
    | some a => cases w₂' with
      | none => exact False.elim (h_ns a hv₂ hv₁ hcol.symm)
      | some b =>
        rw [isProperEdgeColoring_iff_forall_adj] at hT₁_pc
        exact congrArg some (hT₁_pc v₀ a b ((attachLeaf_adj_some_some T₁ x v₀ a).mp hv₁')
          ((attachLeaf_adj_some_some T₁ x v₀ b).mp hv₂') hcol)

private lemma isProperEdgeColoring_subdivideEdge_insert {W V K : Type*} [DecidableEq V]
    {T₀ : SimpleGraph W} {C : TopEdgeLabeling V K} {S : Finset V} {u : V} (hu : u ∉ S)
    {T₁ : SimpleGraph S} (hT₁ : T₁.IsTree) (hsub : IsSubdivisionOf T₀ T₁)
    (hT₁_pc : T₁.IsProperEdgeColoring (EdgeLabeling.pullback C (valHom T₁)))
    {x y : S} (hxy : T₁.Adj x y)
    (hne_uxy : C.get u x.1 (fun h ↦ hu (h ▸ x.2)) ≠ C.get u y.1 (fun h ↦ hu (h ▸ y.2)))
    (hcompat : C.get u x.1 (fun h ↦ hu (h ▸ x.2)) =
      C.get x.1 y.1 (Subtype.coe_ne_coe.mpr hxy.ne))
    (hno_z : ∀ z : S, ∀ (hyz : T₁.Adj y z), z ≠ x →
      C.get u y.1 (fun h ↦ hu (h ▸ y.2)) ≠ C.get y.1 z.1 (Subtype.coe_ne_coe.mpr hyz.ne)) :
    ∃ T₁' : SimpleGraph ↥(insert u S), T₁'.IsTree ∧ IsSubdivisionOf T₀ T₁' ∧
        T₁'.IsProperEdgeColoring (EdgeLabeling.pullback C (valHom T₁')) := by
  classical
  let eIso : S ⊕ Unit ≃ ↥(insert u S) :=
    { toFun := fun | Sum.inl z => ⟨z.1, Finset.mem_insert_of_mem z.2⟩
                   | Sum.inr () => ⟨u, Finset.mem_insert_self u S⟩
      invFun := fun z ↦
        if hz : z.1 = u then Sum.inr ()
        else Sum.inl ⟨z.1, (Finset.mem_insert.mp z.2).resolve_left hz⟩
      left_inv := fun | Sum.inl z => by
                        dsimp; split_ifs with h
                        exacts [absurd h (fun h' ↦ hu (h' ▸ z.2)), rfl]
                      | Sum.inr () => by simp
      right_inv := fun z ↦ by by_cases hz : z.1 = u <;> simp [hz, Subtype.ext_iff] }
  let T₂ := T₁.subdivideEdge s(x, y)
  let T₁' := pushGraph T₂ eIso
  let iso := pushGraphIso T₂ eIso
  refine ⟨T₁', iso.isTree_iff.mp (isTree_subdivideEdge hT₁ hxy),
    (Iso.isSubdivisionOf_iff iso).mp (isSubdivisionOf_subdivideEdge hsub hxy), ?_⟩
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ hv₁ hv₂ hcol
  rcases iso.surjective v, iso.surjective w₁, iso.surjective w₂ with
    ⟨⟨v', rfl⟩, ⟨w₁', rfl⟩, ⟨w₂', rfl⟩⟩
  have hv₁' := iso.map_rel_iff.mp hv₁; have hv₂' := iso.map_rel_iff.mp hv₂
  suffices h : w₁' = w₂' by rw [h]
  cases v' with
  | inr _ => cases w₁' with
    | inr _ => exact ((subdivideEdge_adj_inr_inr T₁ s(x, y) () ()) hv₁').elim
    | inl a => cases w₂' with
      | inr _ => exact ((subdivideEdge_adj_inr_inr T₁ s(x, y) () ()) hv₂').elim
      | inl b =>
        rcases Sym2.mem_iff.mp ((subdivideEdge_adj_inr_inl T₁ s(x, y) () a).mp hv₁') with
          ha | ha <;>
        rcases Sym2.mem_iff.mp ((subdivideEdge_adj_inr_inl T₁ s(x, y) () b).mp hv₂') with
          hb | hb
        · exact congrArg Sum.inl (ha.trans hb.symm)
        · exact absurd ((topGet_congr C _ _ rfl (show valHom T₁' (iso (Sum.inl a)) = x.1 from
            congrArg Subtype.val ha)).symm.trans (hcol.trans (topGet_congr C _ _ rfl
            (show valHom T₁' (iso (Sum.inl b)) = y.1 from congrArg Subtype.val hb)))) hne_uxy
        · exact absurd ((topGet_congr C _ _ rfl (show valHom T₁' (iso (Sum.inl b)) = x.1 from
            congrArg Subtype.val hb)).symm.trans (hcol.symm.trans (topGet_congr C _ _ rfl
            (show valHom T₁' (iso (Sum.inl a)) = y.1 from congrArg Subtype.val ha)))) hne_uxy
        · exact congrArg Sum.inl (ha.trans hb.symm)
  | inl v₀ =>
    have h_ii : ∀ (b : S) (h1 : T₁'.Adj (iso (Sum.inl v₀)) (iso (Sum.inr ())))
        (h2 : T₁'.Adj (iso (Sum.inl v₀)) (iso (Sum.inl b))),
        C.get (valHom T₁' (iso (Sum.inl v₀))) (valHom T₁' (iso (Sum.inr ())))
            ((valHom T₁').map_adj h1) ≠
          C.get (valHom T₁' (iso (Sum.inl v₀))) (valHom T₁' (iso (Sum.inl b)))
            ((valHom T₁').map_adj h2) := by
      intro b h1 h2 hc
      have hv_mem := (subdivideEdge_adj_inl_inr T₁ s(x, y) v₀ ()).mp (iso.map_rel_iff.mp h1)
      obtain ⟨hvb, hne_e⟩ := (subdivideEdge_adj_inl_inl T₁ s(x, y) v₀ b).mp
        (iso.map_rel_iff.mp h2)
      rcases Sym2.mem_iff.mp hv_mem with hvx | hvy
      · have hby : b ≠ y := fun h ↦ hne_e (by rw [hvx, h])
        rw [isProperEdgeColoring_iff_forall_adj] at hT₁_pc
        have hc1 : C.get x.1 u (fun (h : x.1 = u) ↦ hu (h ▸ x.2)) =
            C.get x.1 b.1 (Subtype.coe_ne_coe.mpr (hvx ▸ hvb).ne) :=
          (topGet_congr C _ _ (congrArg Subtype.val hvx) rfl).symm.trans
            (hc.trans (topGet_congr C _ _ (congrArg Subtype.val hvx) rfl))
        rw [EdgeLabeling.get_comm, hcompat] at hc1
        exact hby (hT₁_pc x y b hxy (hvx ▸ hvb) hc1).symm
      · have hbx : b ≠ x := fun h ↦ hne_e (by rw [hvy, h, Sym2.eq_swap])
        apply hno_z b (hvy ▸ hvb) hbx
        have hc1 : C.get y.1 u (fun (h : y.1 = u) ↦ hu (h ▸ y.2)) =
            C.get y.1 b.1 (Subtype.coe_ne_coe.mpr (hvy ▸ hvb).ne) :=
          (topGet_congr C _ _ (congrArg Subtype.val hvy) rfl).symm.trans
            (hc.trans (topGet_congr C _ _ (congrArg Subtype.val hvy) rfl))
        rwa [EdgeLabeling.get_comm] at hc1
    cases w₁' with
    | inr _ => cases w₂' with
      | inr _ => rfl
      | inl b => exact False.elim (h_ii b hv₁ hv₂ hcol)
    | inl a => cases w₂' with
      | inr _ => exact False.elim (h_ii a hv₂ hv₁ hcol.symm)
      | inl b =>
        obtain ⟨hva, _⟩ := (subdivideEdge_adj_inl_inl T₁ s(x, y) v₀ a).mp hv₁'
        obtain ⟨hvb, _⟩ := (subdivideEdge_adj_inl_inl T₁ s(x, y) v₀ b).mp hv₂'
        rw [isProperEdgeColoring_iff_forall_adj] at hT₁_pc
        exact congrArg Sum.inl (hT₁_pc v₀ a b hva hvb hcol)

end TreeSubdivisions

section TheoremOne

/-- **Theorem 1** (`\label{Thm:subdivision of tree}`, repaired with `1 ≤ k`): for every `k ≥ 1`,
every `k`-edge tree `T₀`, and every mono-`C₃`-free complete graph `K_V` with `|V| ≥ (k + 2)!`,
there exists a spanning subdivision `T` of `T₀` on `V` that is properly colored by `C`. -/
theorem thm_subdivision_of_tree (k : ℕ) (hk : 1 ≤ k) {W : Type*} [Finite W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) (hcard_edges : T₀.edgeSet.ncard = k)
    {V : Type*} [Fintype V] (hn : (k + 2).factorial ≤ Fintype.card V)
    {K : Type*} (C : TopEdgeLabeling V K) (hC : IsMonoTriangleFree C) :
    ∃ T : SimpleGraph V, T.IsTree ∧ IsSubdivisionOf T₀ T ∧
      T.IsProperEdgeColoring (EdgeLabeling.pullback C (SimpleGraph.Hom.ofLE le_top)) := by
  classical
  let : Fintype W := Fintype.ofFinite W
  have hpc0 := lem_all_pc_tree k hk hT₀ hcard_edges hn C hC
  rw [hasProperlyColoredCopy_iff] at hpc0
  obtain ⟨f₀, hf₀_pc⟩ := hpc0
  let S₀ : Finset V := Finset.univ.image f₀
  let e₀ : W ≃ S₀ :=
    { toFun := fun w ↦ ⟨f₀ w, Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩
      invFun := fun z ↦ (Finset.mem_image.mp z.2).choose
      left_inv := fun w ↦ f₀.injective (Finset.mem_image.mp
        (Finset.mem_image_of_mem f₀ (Finset.mem_univ w))).choose_spec.2
      right_inv := fun z ↦ Subtype.ext (Finset.mem_image.mp z.2).choose_spec.2 }
  let T₀' := pushGraph T₀ e₀
  let iso₀ := pushGraphIso T₀ e₀
  have hT₀'_pc := isProperEdgeColoring_pullback_of_iso iso₀ C f₀.toHom (valHom T₀')
    (fun _ ↦ rfl) (copyIsProperlyColored_iff.mp hf₀_pc)
  let P_cand (S : Finset V) : Prop :=
    ∃ T₁ : SimpleGraph S, T₁.IsTree ∧ IsSubdivisionOf T₀ T₁ ∧
      T₁.IsProperEdgeColoring (EdgeLabeling.pullback C (valHom T₁))
  let cands : Finset (Finset V) := Finset.univ.filter P_cand
  have hcands_ne : cands.Nonempty :=
    ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T₀', iso₀.isTree_iff.mp hT₀,
      (Iso.isSubdivisionOf_iff iso₀).mp (isSubdivisionOf_refl T₀), hT₀'_pc⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image cands Finset.card hcands_ne
  obtain ⟨T₁, hT₁, hsub, hT₁_pc⟩ := (Finset.mem_filter.mp hS_mem).2
  by_cases hS_univ : S = Finset.univ
  · let eV : S ≃ V :=
      ⟨Subtype.val, fun v ↦ ⟨v, hS_univ ▸ Finset.mem_univ v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let T := pushGraph T₁ eV
    let iso := pushGraphIso T₁ eV
    exact ⟨T, iso.isTree_iff.mp hT₁, (Iso.isSubdivisionOf_iff iso).mp hsub,
      isProperEdgeColoring_pullback_of_iso iso C (valHom T₁) (SimpleGraph.Hom.ofLE le_top)
        (fun _ ↦ rfl) hT₁_pc⟩
  · exfalso
    obtain ⟨u, -, hu⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr hS_univ)
    have hS_nt : Nontrivial S := by
      obtain ⟨e_init, he_init⟩ := Set.nonempty_of_ncard_ne_zero (by omega : T₀.edgeSet.ncard ≠ 0)
      induction e_init using Sym2.ind with | _ w₁ w₂ =>
      obtain ⟨f, hf, _⟩ := (isSubdivisionOf_iff.mp hsub)
      exact ⟨⟨f w₁, f w₂, hf.ne he_init.ne⟩⟩
    obtain ⟨x₀, -, -, hx₀_deg, -⟩ := hT₁.exists_ne_and_degree_eq_one
    obtain ⟨y₀, hx₀y₀, -⟩ := degree_eq_one_iff_existsUnique_adj.mp hx₀_deg
    let compat (a b : S) : Prop :=
      ∃ h : T₁.Adj a b,
        C.get u a.1 (fun h' ↦ hu (h' ▸ a.2)) = C.get a.1 b.1 (Subtype.coe_ne_coe.mpr h.ne)
    have hcompat₀ : compat x₀ y₀ := by
      by_contra hne
      have hne' : C.get u x₀.1 (fun h' ↦ hu (h' ▸ x₀.2)) ≠
          C.get x₀.1 y₀.1 (Subtype.coe_ne_coe.mpr hx₀y₀.ne) := fun h ↦ hne ⟨hx₀y₀, h⟩
      obtain ⟨T₁', hT₁', hsub', hpc'⟩ := isProperEdgeColoring_adjoinLeaf_insert hT₀
        (by omega) hu hT₁ hsub hT₁_pc hx₀_deg hx₀y₀ hne'
      exact absurd (hS_max (insert u S) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, T₁', hT₁', hsub', hpc'⟩))
        (Nat.not_le_of_lt (Finset.card_lt_card (Finset.ssubset_insert hu)))
    let compatPairs : Finset (S × S) := Finset.univ.filter fun p ↦ compat p.1 p.2
    have hcp_ne : compatPairs.Nonempty :=
      ⟨(x₀, y₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcompat₀⟩⟩
    obtain ⟨⟨x, y⟩, hxy_mem, hxy_min⟩ :=
      Finset.exists_min_image compatPairs (fun p ↦ (hT₁.splitSide p.2 p.1).ncard) hcp_ne
    obtain ⟨hxy, hcompat⟩ := (Finset.mem_filter.mp hxy_mem).2
    dsimp only at hxy
    have hux : (⊤ : SimpleGraph V).Adj u x.1 := fun h ↦ hu (h ▸ x.2)
    have hxy_V : (⊤ : SimpleGraph V).Adj x.1 y.1 := Subtype.coe_ne_coe.mpr hxy.ne
    have hyu : (⊤ : SimpleGraph V).Adj y.1 u := fun h ↦ hu (h.symm ▸ y.2)
    have hne_uxy : C.get u x.1 hux ≠ C.get u y.1 hyu.symm := by
      have htri := hC.ne_third hux hxy_V hyu hcompat
      rwa [EdgeLabeling.get_comm (C := C) u y.1] at htri
    have hno_z : ∀ z : S, ∀ (hyz : T₁.Adj y z), z ≠ x →
        C.get u y.1 hyu.symm ≠ C.get y.1 z.1 (Subtype.coe_ne_coe.mpr hyz.ne) := by
      intro z hyz hzx heq
      have hle := hxy_min (y, z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz, heq⟩)
      change (hT₁.splitSide y x).ncard ≤ (hT₁.splitSide z y).ncard at hle
      have hlt := splitSide_ncard_lt hT₁ hxy hyz hzx
      omega
    obtain ⟨T₁', hT₁', hsub', hpc'⟩ :=
      isProperEdgeColoring_subdivideEdge_insert hu hT₁ hsub hT₁_pc hxy hne_uxy hcompat hno_z
    exact absurd (hS_max (insert u S) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, T₁', hT₁', hsub', hpc'⟩))
      (Nat.not_le_of_lt (Finset.card_lt_card (Finset.ssubset_insert hu)))

/-- Corollary of `thm_subdivision_of_tree` returning `HasProperlyColoredCopy C T` directly. -/
theorem thm_subdivision_of_tree_copy (k : ℕ) (hk : 1 ≤ k) {W : Type*} [Finite W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) (hcard_edges : T₀.edgeSet.ncard = k)
    {V : Type*} [Fintype V] (hn : (k + 2).factorial ≤ Fintype.card V)
    {K : Type*} (C : TopEdgeLabeling V K) (hC : IsMonoTriangleFree C) :
    ∃ T : SimpleGraph V, T.IsTree ∧ IsSubdivisionOf T₀ T ∧ HasProperlyColoredCopy C T := by
  obtain ⟨T, hT, hsub, hpc⟩ := thm_subdivision_of_tree k hk hT₀ hcard_edges hn C hC
  exact ⟨T, hT, hsub, hasProperlyColoredCopy_iff.mpr
    ⟨⟨SimpleGraph.Hom.ofLE le_top, Function.injective_id⟩, copyIsProperlyColored_iff.mpr hpc⟩⟩

/-- **Case-1 erratum at `k = 0`** (`main-submit.tex:90-92`):
when `k = 0` (`T₀ = K₁` on `Fin 1`), taking `n = 2 ≥ (0 + 2)!` and the monochromatic coloring of
`K₂` (which is vacuously mono-`C₃`-free), no tree on `Fin 2` is a subdivision of `K₁`. Hence the
`1 ≤ k` hypothesis in `thm_subdivision_of_tree` is essential. -/
theorem thm_subdivision_of_tree_zero_counterexample :
    (⊥ : SimpleGraph (Fin 1)).IsTree ∧
      (⊥ : SimpleGraph (Fin 1)).edgeSet.ncard = 0 ∧
      (0 + 2).factorial ≤ Fintype.card (Fin 2) ∧
      IsMonoTriangleFree (fun _ ↦ true : TopEdgeLabeling (Fin 2) Bool) ∧
      ¬ ∃ T : SimpleGraph (Fin 2),
        T.IsTree ∧ IsSubdivisionOf (⊥ : SimpleGraph (Fin 1)) T := by
  refine ⟨IsTree.of_subsingleton, by rw [edgeSet_bot, Set.ncard_empty], by decide, ?_, ?_⟩
  · exact (isMonoTriangleFree_top_iff (C := (fun _ ↦ true : TopEdgeLabeling (Fin 2) Bool))).mpr
      fun {u v w} huv hvw hwu ↦ absurd (⟨huv, hvw, hwu⟩ : u ≠ v ∧ v ≠ w ∧ w ≠ u)
        ((by decide : ∀ a b c : Fin 2, ¬ (a ≠ b ∧ b ≠ c ∧ c ≠ a)) u v w)
  · rintro ⟨T, -, hsub⟩
    obtain ⟨f, _, P, _, _, _, _, hcov, _⟩ := isSubdivisionOf_iff.mp hsub
    have h_ex : ∀ z : Fin 2, ∃ w : Fin 1, f w = z := fun z ↦
      (hcov z).elim id (by rintro ⟨u, v, huv, -⟩; exact False.elim huv)
    obtain ⟨w0, hw0⟩ := h_ex 0; obtain ⟨w1, hw1⟩ := h_ex 1
    rw [Subsingleton.elim w0 w1] at hw0
    exact absurd (hw0.symm.trans hw1) (by decide)

/-- Explicit refutation of the `k = 0` instance of `Thm:subdivision of tree`. -/
theorem not_thm_subdivision_of_tree_zero :
    ¬ (∀ {W : Type} [Fintype W] {T₀ : SimpleGraph W},
        T₀.IsTree → T₀.edgeSet.ncard = 0 →
        ∀ {V : Type} [Fintype V], (0 + 2).factorial ≤ Fintype.card V →
        ∀ {K : Type} (C : TopEdgeLabeling V K),
        IsMonoTriangleFree C →
        ∃ T : SimpleGraph V, T.IsTree ∧ IsSubdivisionOf T₀ T ∧
          T.IsProperEdgeColoring (EdgeLabeling.pullback C (SimpleGraph.Hom.ofLE le_top))) := by
  intro h
  obtain ⟨hT₀, hcard, hle, hC, hno⟩ := thm_subdivision_of_tree_zero_counterexample
  obtain ⟨T, hT, hsub, -⟩ := h hT₀ hcard hle _ hC
  exact hno ⟨T, hT, hsub⟩

private lemma iso_pathGraph_of_isSubdivisionOf_one {W V : Type*} [Finite W] [Fintype V]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) (hcard : T₀.edgeSet.ncard = 1)
    {T : SimpleGraph V} (hsub : IsSubdivisionOf T₀ T) :
    Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  classical
  let : Fintype W := Fintype.ofFinite W
  have hW2 : Fintype.card W = 2 := by
    have h := hT₀.ncard_edgeSet_add_one; rw [Nat.card_eq_fintype_card, hcard] at h; omega
  obtain ⟨e₀, he₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : T₀.edgeSet.ncard ≠ 0)
  induction e₀ using Sym2.ind with | _ a b =>
  have hab : T₀.Adj a b := he₀
  have hall_W : ∀ w : W, w = a ∨ w = b := by
    intro w; by_contra hne; push Not at hne
    have h3 : ({w, a, b} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_pair hab.ne]
    have hle := Finset.card_le_univ ({w, a, b} : Finset W); omega
  rw [isSubdivisionOf_iff] at hsub
  obtain ⟨f, -, P, hsymm, hpath, -, -, hcov, hedge⟩ := hsub
  let p := P hab; have hp : p.IsPath := hpath hab
  have hsupp_all : ∀ z : V, z ∈ p.support := fun z ↦ by
    rcases hcov z with ⟨w, rfl⟩ | ⟨u, v, huv, hz⟩
    · rcases hall_W w with rfl | rfl <;> [exact p.start_mem_support; exact p.end_mem_support]
    · rcases hall_W u with rfl | rfl <;> rcases hall_W v with rfl | rfl <;>
        first | exact absurd rfl huv.ne | exact hz |
          rwa [hsymm hab, Walk.support_reverse, List.mem_reverse] at hz
  have hedges_all : ∀ {x y : V}, T.Adj x y → s(x, y) ∈ p.edges := fun {x y} hxy ↦ by
    obtain ⟨u, v, huv, he⟩ := hedge hxy
    rcases hall_W u with rfl | rfl <;> rcases hall_W v with rfl | rfl <;>
      first | exact absurd rfl huv.ne | exact he |
        rwa [hsymm hab, Walk.edges_reverse, List.mem_reverse] at he
  have hfin_eq : p.support.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun z ↦ List.mem_toFinset.mpr (hsupp_all z)
  have hlen : p.length + 1 = Fintype.card V := by
    rw [← Walk.length_support, ← List.toFinset_card_of_nodup hp.support_nodup, hfin_eq,
      Finset.card_univ]
  let eSub : T ≃g p.toSubgraph.coe :=
    { toFun := fun z ↦ ⟨z, p.mem_verts_toSubgraph.mpr (hsupp_all z)⟩
      invFun := Subtype.val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {x y} ↦
        ⟨fun h ↦ p.toSubgraph.adj_sub ((p.toSubgraph.coe_adj _ _).mp h),
         fun h ↦ (p.toSubgraph.coe_adj _ _).mpr (Walk.adj_toSubgraph_iff_mem_edges.mpr
           (hedges_all h))⟩ }
  let eFin : pathGraph (p.length + 1) ≃g pathGraph (Fintype.card V) :=
    { toEquiv := finCongr hlen, map_rel_iff' := by simp [pathGraph_adj] }
  exact ⟨eSub.trans (hp.pathGraphIsoToSubgraph.symm.trans eFin)⟩

/-- Verification of `Conj:spanning tree` (`SpanningTreeSubdivisionConjecture`) for `k ≤ 1`. -/
theorem spanningTreeSubdivisionConjecture_le_one :
    ∀ k ≤ 1, ∃ f : ℕ, ∀ (W : Type) [Fintype W] (T₀ : SimpleGraph W),
      T₀.IsTree → T₀.edgeSet.ncard = k →
      ∀ (n : ℕ), f ≤ n →
      ∀ (V : Type) [Fintype V] (T : SimpleGraph V),
      Fintype.card V = n → T.IsTree → IsSubdivisionOf T₀ T →
      ∀ (K : Type) (C : TopEdgeLabeling (Fin n) K),
        IsMonoTriangleFree C → HasProperlyColoredCopy C T := by
  intro k hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · refine ⟨2, fun W _ T₀ hT₀ hcard n hn V _ T hVn hT hsub K C hC ↦ ?_⟩
    have hW1 : Fintype.card W = 1 := by
      have h := hT₀.ncard_edgeSet_add_one; rw [Nat.card_eq_fintype_card, hcard] at h; omega
    obtain ⟨f, _, P, _, _, _, _, hcov, _⟩ := isSubdivisionOf_iff.mp hsub
    have hV1 : Fintype.card V ≤ 1 := by
      rw [← hW1]
      refine Fintype.card_le_of_surjective f fun z ↦ (hcov z).elim id fun ⟨u, v, huv, _⟩ ↦ ?_
      have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact False.elim (huv.ne (Subsingleton.elim u v))
    omega
  · refine ⟨6, fun W _ T₀ hT₀ hcard n hn V _ T hVn hT hsub K C hC ↦ ?_⟩
    have hn_fac : (1 + 2).factorial ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]; exact le_trans (by decide) hn
    obtain ⟨T', -, hsub', hcopy'⟩ :=
      thm_subdivision_of_tree_copy 1 (le_refl 1) hT₀ hcard hn_fac C hC
    obtain ⟨e1⟩ := iso_pathGraph_of_isSubdivisionOf_one hT₀ hcard hsub'
    obtain ⟨e2⟩ := iso_pathGraph_of_isSubdivisionOf_one hT₀ hcard hsub
    have eV : pathGraph (Fintype.card (Fin n)) ≃g pathGraph (Fintype.card V) :=
      { toEquiv := finCongr (by rw [Fintype.card_fin, hVn])
        map_rel_iff' := by simp [pathGraph_adj] }
    exact hcopy'.of_target_iso ((e1.trans eV).trans e2.symm)

/-- Verification of `Conj:spanning tree` (`SpanningTreeSubdivisionConjecture`, `arXiv:2403.09082v3`
formulation with threshold `f(T₀)`) whenever `T₀.edgeSet.ncard ≤ 1`. -/
theorem spanningTreeSubdivisionConjecture_of_edgeSet_ncard_le_one :
    ∀ (W : Type) [Finite W] (T₀ : SimpleGraph W), T₀.IsTree → T₀.edgeSet.ncard ≤ 1 →
      ∃ f : ℕ, ∀ (n : ℕ), f ≤ n →
      ∀ (V : Type) [Fintype V] (T : SimpleGraph V),
        Fintype.card V = n → T.IsTree → IsSubdivisionOf T₀ T →
      ∀ (K : Type) (C : TopEdgeLabeling (Fin n) K),
        IsMonoTriangleFree C → HasProperlyColoredCopy C T := by
  intro W _ T₀ hT₀ hk
  let : Fintype W := Fintype.ofFinite W
  obtain ⟨f, hf⟩ := spanningTreeSubdivisionConjecture_le_one T₀.edgeSet.ncard hk
  exact ⟨f, fun n hn V _ T hVn hT hsub K C hC ↦ hf W T₀ hT₀ rfl n hn V T hVn hT hsub K C hC⟩

end TheoremOne

end Papers.arxiv_2403_09082
