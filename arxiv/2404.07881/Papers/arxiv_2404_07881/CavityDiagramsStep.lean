module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.CavityDiagramsBase

/-!
# Cavity Diagrams: Non-Backtracking Step and Vector Embedding

Defines non-backtracking propagation (`nbStepForward`, `nbStepCollide`) and embedding of regular
vector diagrams as cavity diagrams (`ofVectorDiagram`, `pinNonRoot`).
-/

public section

namespace Papers.arxiv_2404_07881

open scoped BigOperators

namespace CavityDiagram

/-! ### Section 3: Non-Backtracking Propagation (`y_{i → j} = ∑_{k ≠ j} A_{ik} x_{k → i}`) -/

private theorem fin_val_one_of_add_two (k : ℕ) : (1 : Fin (k + 2)).1 = 1 := by
  change 1 % (k + 2) = 1
  exact Nat.mod_eq_of_lt (by omega)

/-- Forward step of non-backtracking propagation: starting from $\alpha$ (with roots `0` = $k$ and
`1` = $i$), add edge `s(0, 1)` ($A_{ik}$), unroot $k$ (making it a non-root vertex), keep $i$ as
new root `0`, and introduce a fresh isolated root `1` ($j$). -/
@[expose] def nbStepForward (α : CavityDiagram) : CavityDiagram where
  numNonRoot := α.numNonRoot + 1
  edges1 :=
    let embed : Fin (α.numNonRoot + 2) → Fin (α.numNonRoot + 3) :=
      fun v ↦ if v.1 = 0 then ⟨2, by omega⟩
              else if v.1 = 1 then 0
              else ⟨v.1 + 1, by omega⟩
    s(0, ⟨2, by omega⟩) ::ₘ α.edges1.map (Sym2.map embed)
  edges2 :=
    let embed : Fin (α.numNonRoot + 2) → Fin (α.numNonRoot + 3) :=
      fun v ↦ if v.1 = 0 then ⟨2, by omega⟩
              else if v.1 = 1 then 0
              else ⟨v.1 + 1, by omega⟩
    α.edges2.map (Sym2.map embed)
  no_isolated_nonroot := fun w hw0 hw1 ↦ by
    let embed : Fin (α.numNonRoot + 2) → Fin (α.numNonRoot + 3) :=
      fun v ↦ if v.1 = 0 then ⟨2, by omega⟩
              else if v.1 = 1 then 0
              else ⟨v.1 + 1, by omega⟩
    by_cases hw2 : w.1 = 2
    · have hw_eq : w = ⟨2, by omega⟩ := Fin.ext hw2
      rw [hw_eq]
      exact ⟨s(0, ⟨2, by omega⟩), Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)),
        Sym2.mem_mk_right _ _⟩
    · have hw_ge3 : 3 ≤ w.1 := by
        have h0 : w.1 ≠ 0 := fun h ↦ hw0 (Fin.ext h)
        have h1 : w.1 ≠ 1 := fun h ↦ hw1 (Fin.ext (h.trans (fin_val_one_of_add_two _).symm))
        omega
      let u : Fin (α.numNonRoot + 2) := ⟨w.1 - 1, by omega⟩
      have hu0 : u ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [u] at this; omega
      have hu1 : u ≠ 1 := fun h ↦ by
        have := congrArg Fin.val h; rw [fin_val_one_of_add_two] at this; dsimp only [u] at this
        omega
      obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot u hu0 hu1
      have hmap_u : embed u = w := by
        ext; simp [embed, u, show w.1 - 1 ≠ 0 by omega, show w.1 - 1 ≠ 1 by omega]; omega
      refine ⟨e.map embed, ?_, Sym2.mem_map.mpr ⟨u, hmem, hmap_u⟩⟩
      rcases Multiset.mem_add.mp he with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem
          (Multiset.mem_map_of_mem _ h1)))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h2))

theorem nbStepForward_numNonRoot (α : CavityDiagram) :
    α.nbStepForward.numNonRoot = α.numNonRoot + 1 := rfl

theorem nbStepForward_edges1 (α : CavityDiagram) :
    α.nbStepForward.edges1 =
      let embed : Fin (α.numNonRoot + 2) → Fin (α.numNonRoot + 3) :=
        fun v ↦ if v.1 = 0 then ⟨2, by omega⟩
                else if v.1 = 1 then 0
                else ⟨v.1 + 1, by omega⟩
      s(0, ⟨2, by omega⟩) ::ₘ α.edges1.map (Sym2.map embed) := rfl

theorem nbStepForward_edges2 (α : CavityDiagram) :
    α.nbStepForward.edges2 =
      let embed : Fin (α.numNonRoot + 2) → Fin (α.numNonRoot + 3) :=
        fun v ↦ if v.1 = 0 then ⟨2, by omega⟩
                else if v.1 = 1 then 0
                else ⟨v.1 + 1, by omega⟩
      α.edges2.map (Sym2.map embed) := rfl

/-- Collision step of non-backtracking propagation: starting from $\alpha$ (with roots `0` = $k$,
`1` = $i$), add edge `s(0, 1)` ($A_{ik}$), unroot $k$ to become non-root vertex `v` (via swapping
with the chosen non-root vertex `v` of $\alpha$), keep $i$ as new root `0`, and promote `v` to
become the new root `1` ($j$). -/
@[expose] def nbStepCollide (α : CavityDiagram) (v : Fin α.numNonRoot) : CavityDiagram :=
  let v' : Fin (α.numNonRoot + 2) := ⟨v.1 + 2, by omega⟩
  -- Permutation sending old `1` (i) ↦ `0`, old `v'` (j) ↦ `1`, old `0` (k) ↦ `v'`
  let perm : Equiv.Perm (Fin (α.numNonRoot + 2)) :=
    (Equiv.swap (0 : Fin (α.numNonRoot + 2)) 1).trans (Equiv.swap 1 v')
  { numNonRoot := α.numNonRoot
    edges1 := s(0, v') ::ₘ α.edges1.map (Sym2.map perm)
    edges2 := α.edges2.map (Sym2.map perm)
    no_isolated_nonroot := fun w hw0 hw1 ↦ by
      by_cases hwv : w = v'
      · rw [hwv]
        exact ⟨s(0, v'), Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)),
          Sym2.mem_mk_right _ _⟩
      · have hpw : perm w = w := by
          have hwv' : w ≠ v' := hwv
          simp [perm, Equiv.swap_apply_of_ne_of_ne hw0 hw1,
            Equiv.swap_apply_of_ne_of_ne hw1 hwv']
        obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot w hw0 hw1
        refine ⟨e.map perm, ?_, Sym2.mem_map.mpr ⟨w, hmem, hpw⟩⟩
        rcases Multiset.mem_add.mp he with h1 | h2
        · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem
            (Multiset.mem_map_of_mem _ h1)))
        · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h2)) }

theorem nbStepCollide_numNonRoot (α : CavityDiagram) (v : Fin α.numNonRoot) :
    (α.nbStepCollide v).numNonRoot = α.numNonRoot := rfl

theorem nbStepCollide_edges1 (α : CavityDiagram) (v : Fin α.numNonRoot) :
    (α.nbStepCollide v).edges1 =
      let v' : Fin (α.numNonRoot + 2) := ⟨v.1 + 2, by omega⟩
      let perm : Equiv.Perm (Fin (α.numNonRoot + 2)) :=
        (Equiv.swap (0 : Fin (α.numNonRoot + 2)) 1).trans (Equiv.swap 1 v')
      s(0, v') ::ₘ α.edges1.map (Sym2.map perm) := rfl

theorem nbStepCollide_edges2 (α : CavityDiagram) (v : Fin α.numNonRoot) :
    (α.nbStepCollide v).edges2 =
      let v' : Fin (α.numNonRoot + 2) := ⟨v.1 + 2, by omega⟩
      let perm : Equiv.Perm (Fin (α.numNonRoot + 2)) :=
        (Equiv.swap (0 : Fin (α.numNonRoot + 2)) 1).trans (Equiv.swap 1 v')
      α.edges2.map (Sym2.map perm) := rfl

private theorem nbForwardEmbed_inj (m : ℕ) :
    Function.Injective (fun v : Fin (m + 2) ↦
      if v.1 = 0 then (⟨2, by omega⟩ : Fin (m + 3))
      else if v.1 = 1 then 0
      else ⟨v.1 + 1, by omega⟩) := by
  intro x y hxy
  dsimp only at hxy
  split_ifs at hxy <;>
    (have hv := congrArg Fin.val hxy; (try dsimp only at hv)
     (try simp only [Fin.val_zero] at hv)
     exact Fin.ext (by omega))

/-- Exact expansion of the non-backtracking sum $\sum_{k \ne j} A_{ik} Z_{\alpha, k \to i}(A)$
for $i \ne j$ and symmetric $A$. -/
theorem evalCavity_nbStep (α : CavityDiagram) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ u v, A u v = A v u) {i j : Fin n} (hij : i ≠ j) :
    ∑ k ∈ Finset.univ.erase j, A i k * α.evalCavity A k i =
      α.nbStepForward.evalCavity A i j +
        ∑ v : Fin α.numNonRoot, (α.nbStepCollide v).evalCavity A i j := by
  classical
  let embed : Fin (α.numNonRoot + 2) → Fin (α.numNonRoot + 3) :=
    fun v ↦ if v.1 = 0 then ⟨2, by omega⟩ else if v.1 = 1 then 0 else ⟨v.1 + 1, by omega⟩
  have hembed_inj : Function.Injective embed := nbForwardEmbed_inj α.numNonRoot
  let embF : Fin (α.numNonRoot + 2) ↪ Fin (α.numNonRoot + 3) := ⟨embed, hembed_inj⟩
  have hLHS : ∑ k ∈ Finset.univ.erase j, A i k * α.evalCavity A k i =
      ∑ f ∈ Finset.univ.filter (fun f : Fin (α.numNonRoot + 2) ↪ Fin n ↦ f 1 = i ∧ f 0 ≠ j),
        A i (f 0) *
          ((α.edges1.map fun e ↦ sym2Entry A (e.map f)).prod *
           (α.edges2.map fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹).prod) := by
    simp only [evalCavity_eq, Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
    · rintro ⟨k, f⟩ hp
      have hk : k ≠ j := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).1).1
      have ⟨hf0, hf1⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1, hf0.symm ▸ hk⟩
    · rintro ⟨k₁, f₁⟩ hp₁ ⟨k₂, f₂⟩ hp₂ hf
      dsimp only at hf; subst hf
      have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2.1
      have h2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2.1
      have hk : k₁ = k₂ := h1.symm.trans h2
      subst hk; rfl
    · intro f hf
      have ⟨hf1, hf0⟩ := (Finset.mem_filter.mp hf).2
      exact ⟨⟨f 0, f⟩, Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨hf0, Finset.mem_univ _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hf1⟩⟩, rfl⟩
    · rintro ⟨k, f⟩ hp
      have hf0 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.1
      rw [hf0]
  rw [hLHS]
  let S_all := Finset.univ.filter
    (fun f : Fin (α.numNonRoot + 2) ↪ Fin n ↦ f 1 = i ∧ f 0 ≠ j)
  let S_fwd := S_all.filter (fun f ↦ ∀ v : Fin α.numNonRoot, f ⟨v.1 + 2, by omega⟩ ≠ j)
  let S_col := S_all.filter (fun f ↦ ∃ v : Fin α.numNonRoot, f ⟨v.1 + 2, by omega⟩ = j)
  have hpart : ∑ f ∈ S_all, A i (f 0) *
        ((α.edges1.map fun e ↦ sym2Entry A (e.map f)).prod *
         (α.edges2.map fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹).prod) =
      (∑ f ∈ S_fwd, A i (f 0) *
        ((α.edges1.map fun e ↦ sym2Entry A (e.map f)).prod *
         (α.edges2.map fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹).prod)) +
      (∑ f ∈ S_col, A i (f 0) *
        ((α.edges1.map fun e ↦ sym2Entry A (e.map f)).prod *
         (α.edges2.map fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹).prod)) := by
    have hdisj : Disjoint S_fwd S_col := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hf2).2
      exact (Finset.mem_filter.mp hf1).2 v hv
    have hunion : S_all = S_fwd ∪ S_col := by
      ext f
      simp only [S_fwd, S_col, Finset.mem_union, Finset.mem_filter]
      by_cases h : ∃ v : Fin α.numNonRoot, f ⟨v.1 + 2, by omega⟩ = j
      · simp [h]
      · push Not at h; simp [h]
    rw [hunion, Finset.sum_union hdisj]
  rw [hpart]
  congr 1
  · -- Forward part = α.nbStepForward.evalCavity A i j
    dsimp only [evalCavity_eq, nbStepForward]
    symm
    have hemb1 : embed 1 = 0 := by
      dsimp only [embed]
      rw [ite_eq_right (by rw [fin_val_one_of_add_two]; omega),
        ite_eq_left (fin_val_one_of_add_two _)]
    have hemb0 : embed 0 = ⟨2, by omega⟩ := by simp [embed]
    refine Finset.sum_bij (fun g _ ↦ embF.trans g) ?_ ?_ ?_ ?_
    · intro g hg
      have ⟨hg0, hg1⟩ := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · change g (embed 1) = i; rw [hemb1]; exact hg0
      · intro h0
        change g (embed 0) = j at h0
        rw [hemb0] at h0
        have hv := congrArg Fin.val (g.injective (h0.trans hg1.symm))
        rw [fin_val_one_of_add_two] at hv; dsimp only at hv; omega
      · intro v hv
        change g (embed ⟨v.1 + 2, by omega⟩) = j at hv
        have hev : embed ⟨v.1 + 2, by omega⟩ = ⟨v.1 + 3, by omega⟩ := by
          dsimp only [embed]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [hev] at hv
        have hv' := congrArg Fin.val (g.injective (hv.trans hg1.symm))
        rw [fin_val_one_of_add_two] at hv'; dsimp only at hv'; omega
    · intro g₁ hg₁ g₂ hg₂ hEq
      have ⟨h10, h11⟩ := (Finset.mem_filter.mp hg₁).2
      have ⟨h20, h21⟩ := (Finset.mem_filter.mp hg₂).2
      refine Function.Embedding.ext fun w ↦ ?_
      by_cases hw0 : w.1 = 0
      · have hw : w = 0 := Fin.ext hw0; rw [hw]; exact h10.trans h20.symm
      · by_cases hw1 : w.1 = 1
        · have hw : w = 1 := Fin.ext (hw1.trans (fin_val_one_of_add_two _).symm)
          rw [hw]; exact h11.trans h21.symm
        · by_cases hw2 : w.1 = 2
          · have hw : w = ⟨2, by omega⟩ := Fin.ext hw2; rw [hw]
            have h := congrArg (fun f : Fin (α.numNonRoot + 2) ↪ Fin n ↦ f 0) hEq
            change g₁ (embed 0) = g₂ (embed 0) at h
            rwa [hemb0] at h
          · have h := congrArg
              (fun f : Fin (α.numNonRoot + 2) ↪ Fin n ↦ f ⟨w.1 - 1, by omega⟩) hEq
            have hw_eq : embF ⟨w.1 - 1, by omega⟩ = w := by
              ext; simp [embF, embed, show w.1 - 1 ≠ 0 by omega, show w.1 - 1 ≠ 1 by omega]; omega
            simpa [hw_eq] using h
    · intro f hf
      have ⟨hfS, hf_no⟩ := Finset.mem_filter.mp hf
      have ⟨hf1, hf0⟩ := (Finset.mem_filter.mp hfS).2
      let gfun : Fin (α.numNonRoot + 3) → Fin n := fun w ↦
        if w.1 = 0 then i
        else if w.1 = 1 then j
        else if w.1 = 2 then f 0
        else f ⟨w.1 - 1, by omega⟩
      have hg_inj : Function.Injective gfun := by
        intro x y hxy
        dsimp only [gfun] at hxy
        split_ifs at hxy with hx0 hx1 hx2 hy0 hy1 hy2 <;> first
          | exact Fin.ext (by omega)
          | (have h := congrArg Fin.val (f.injective (hf1.trans hxy))
             rw [fin_val_one_of_add_two] at h; (try dsimp only at h)
             (try simp only [Fin.val_zero] at h); omega)
          | (have h := congrArg Fin.val (f.injective (hf1.trans hxy.symm))
             rw [fin_val_one_of_add_two] at h; (try dsimp only at h)
             (try simp only [Fin.val_zero] at h); omega)
          | (exact absurd hxy.symm (by
              have h := hf_no ⟨y.1 - 3, by omega⟩
              have heq : (⟨y.1 - 3 + 2, by omega⟩ : Fin (α.numNonRoot + 2)) =
                ⟨y.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rwa [heq] at h))
          | (exact absurd hxy (by
              have h := hf_no ⟨x.1 - 3, by omega⟩
              have heq : (⟨x.1 - 3 + 2, by omega⟩ : Fin (α.numNonRoot + 2)) =
                ⟨x.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rwa [heq] at h))
          | (have h := congrArg Fin.val (f.injective hxy)
             dsimp only at h; (try simp only [Fin.val_zero] at h)
             exact Fin.ext (by omega))
      have hg0 : gfun 0 = i := by simp [gfun]
      have hg1 : gfun 1 = j := by
        dsimp only [gfun]
        rw [ite_eq_right (by rw [fin_val_one_of_add_two]; omega),
          ite_eq_left (fin_val_one_of_add_two _)]
      refine ⟨⟨gfun, hg_inj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg0, hg1⟩, ?_⟩
      refine Function.Embedding.ext fun u ↦ ?_
      by_cases hu0 : u.1 = 0
      · have hu : u = 0 := Fin.ext hu0; rw [hu]; simp [embF, embed, gfun]
      · by_cases hu1 : u.1 = 1
        · have hu : u = 1 := Fin.ext (hu1.trans (fin_val_one_of_add_two _).symm)
          rw [hu]; change gfun (embed 1) = f 1; rw [hemb1, hg0, hf1]
        · change gfun (embed u) = f u
          have heu : embed u = ⟨u.1 + 1, by omega⟩ := by
            dsimp only [embed]; rw [ite_eq_right hu0, ite_eq_right hu1]
          rw [heu]
          dsimp only [gfun]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          exact congrArg f (Fin.ext (by dsimp only; omega))
    · intro g hg
      have ⟨hg0, _⟩ := (Finset.mem_filter.mp hg).2
      have h1 : g ⟨2, by omega⟩ = (embF.trans g) 0 := by
        change g ⟨2, by omega⟩ = g (embed 0); rw [hemb0]
      have hm1 : (α.edges1.map (Sym2.map embed)).map (fun e ↦ sym2Entry A (e.map g)) =
          α.edges1.map (fun e ↦ sym2Entry A (e.map (embF.trans g))) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ x y => rfl
      have hm2 : (α.edges2.map (Sym2.map embed)).map
            (fun e ↦ sym2Entry A (e.map g) ^ 2 - (n : ℝ)⁻¹) =
          α.edges2.map (fun e ↦ sym2Entry A (e.map (embF.trans g)) ^ 2 - (n : ℝ)⁻¹) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ x y => rfl
      have hg0' : g 0 = i := hg0
      rw [Multiset.map_cons, Multiset.prod_cons]
      change (sym2Entry A (Sym2.map g s(0, ⟨2, by omega⟩)) *
          ((α.edges1.map (Sym2.map embed)).map (fun e ↦ sym2Entry A (e.map g))).prod) *
        ((α.edges2.map (Sym2.map embed)).map
          (fun e ↦ sym2Entry A (e.map g) ^ 2 - (n : ℝ)⁻¹)).prod = _
      rw [Sym2.map_mk, hg0', sym2Entry_eq_of_symm hA, h1, hm1, hm2]
      ring
  · -- Collision part = ∑ v, (α.nbStepCollide v).evalCavity A i j
    let perm (v : Fin α.numNonRoot) : Equiv.Perm (Fin (α.numNonRoot + 2)) :=
      (Equiv.swap (0 : Fin (α.numNonRoot + 2)) 1).trans
        (Equiv.swap 1 ⟨v.1 + 2, by omega⟩)
    have hColRHS : ∑ v : Fin α.numNonRoot, (α.nbStepCollide v).evalCavity A i j =
        ∑ p ∈ (Finset.univ : Finset (Fin α.numNonRoot)).sigma
          (fun _ ↦ Finset.univ.filter
            (fun g : Fin (α.numNonRoot + 2) ↪ Fin n ↦ g 0 = i ∧ g 1 = j)),
          ((s(0, ⟨p.1.1 + 2, by omega⟩) ::ₘ α.edges1.map (Sym2.map (perm p.1))).map
              fun e ↦ sym2Entry A (e.map p.2)).prod *
          ((α.edges2.map (Sym2.map (perm p.1))).map
              fun e ↦ sym2Entry A (e.map p.2) ^ 2 - (n : ℝ)⁻¹).prod := by
      dsimp only [evalCavity_eq, nbStepCollide, perm]
      exact Finset.sum_sigma' Finset.univ
        (fun _ : Fin α.numNonRoot ↦ Finset.univ.filter
          (fun g : Fin (α.numNonRoot + 2) ↪ Fin n ↦ g 0 = i ∧ g 1 = j))
        (fun v g ↦
          ((s(0, ⟨v.1 + 2, by omega⟩) ::ₘ α.edges1.map (Sym2.map (perm v))).map
              fun e ↦ sym2Entry A (e.map g)).prod *
          ((α.edges2.map (Sym2.map (perm v))).map
              fun e ↦ sym2Entry A (e.map g) ^ 2 - (n : ℝ)⁻¹).prod)
    rw [hColRHS]
    symm
    have h01 : (0 : Fin (α.numNonRoot + 2)) ≠ 1 := fun h ↦ by
      have hv := congrArg Fin.val h; rw [fin_val_one_of_add_two] at hv; simp at hv
    have hpv_all : ∀ v : Fin α.numNonRoot, perm v ⟨v.1 + 2, by omega⟩ = 1 := fun v ↦ by
      dsimp only [perm]
      have hne0 : (⟨v.1 + 2, by omega⟩ : Fin (α.numNonRoot + 2)) ≠ 0 := fun h ↦ by
        have hv := congrArg Fin.val h; simp at hv
      have hne1 : (⟨v.1 + 2, by omega⟩ : Fin (α.numNonRoot + 2)) ≠ 1 := fun h ↦ by
        have hv := congrArg Fin.val h; rw [fin_val_one_of_add_two] at hv; dsimp only at hv; omega
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1, Equiv.swap_apply_right]
    have hp1_all : ∀ v : Fin α.numNonRoot, perm v 1 = 0 := fun v ↦ by
      dsimp only [perm]; rw [Equiv.trans_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne h01
          (fun h ↦ by have hv := congrArg Fin.val h; simp at hv)]
    have hp0_all : ∀ v : Fin α.numNonRoot, perm v 0 = ⟨v.1 + 2, by omega⟩ := fun v ↦ by
      dsimp only [perm]; rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_left]
    refine Finset.sum_bij (fun p _ ↦ (perm p.1).toEmbedding.trans p.2) ?_ ?_ ?_ ?_
    · rintro ⟨v, g⟩ hp
      have ⟨hg0, hg1⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ⟨v, ?_⟩⟩
      · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hp1_all v, hg0]
      · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hp0_all v]
        intro hEq
        have hval := congrArg Fin.val (g.injective (hEq.trans hg1.symm))
        rw [fin_val_one_of_add_two] at hval; dsimp only at hval; omega
      · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hpv_all v, hg1]
    · rintro ⟨v₁, g₁⟩ hp₁ ⟨v₂, g₂⟩ hp₂ hEq
      have ⟨_, h11⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
      have ⟨_, h21⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
      have hv_eq : v₁ = v₂ := by
        have h1 := congrArg (fun f : Fin (α.numNonRoot + 2) ↪ Fin n ↦ f ⟨v₁.1 + 2, by omega⟩) hEq
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hpv_all v₁, h11] at h1
        have h2 := g₂.injective (h21.trans h1)
        have h3 := (perm v₂).injective (h2.symm.trans (hpv_all v₂).symm)
        have h4 := congrArg Fin.val h3; dsimp only at h4
        exact Fin.ext (by omega)
      subst hv_eq
      have hg_eq : g₁ = g₂ := by
        refine Function.Embedding.ext fun w ↦ ?_
        have h := congrArg (fun f : Fin (α.numNonRoot + 2) ↪ Fin n ↦ f ((perm v₁).symm w)) hEq
        simpa using h
      subst hg_eq; rfl
    · intro f hf
      have ⟨hfS, v, hv⟩ := Finset.mem_filter.mp hf
      have ⟨hf1, _⟩ := (Finset.mem_filter.mp hfS).2
      let g : Fin (α.numNonRoot + 2) ↪ Fin n := (perm v).symm.toEmbedding.trans f
      refine ⟨⟨v, g⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩, ?_⟩
      · change f ((perm v).symm 0) = i
        rw [← hp1_all v, Equiv.symm_apply_apply]; exact hf1
      · change f ((perm v).symm 1) = j
        rw [← hpv_all v, Equiv.symm_apply_apply]; exact hv
      · refine Function.Embedding.ext fun u ↦ ?_; simp [g]
    · rintro ⟨v, g⟩ hp
      have ⟨hg0, _⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      have h1 : g ⟨v.1 + 2, by omega⟩ = ((perm v).toEmbedding.trans g) 0 := by
        simp [hp0_all v]
      have hm1 : (α.edges1.map (Sym2.map (perm v))).map (fun e ↦ sym2Entry A (e.map g)) =
          α.edges1.map (fun e ↦ sym2Entry A (e.map ((perm v).toEmbedding.trans g))) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ x y => rfl
      have hm2 : (α.edges2.map (Sym2.map (perm v))).map
            (fun e ↦ sym2Entry A (e.map g) ^ 2 - (n : ℝ)⁻¹) =
          α.edges2.map (fun e ↦ sym2Entry A (e.map ((perm v).toEmbedding.trans g)) ^ 2 -
            (n : ℝ)⁻¹) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ x y => rfl
      rw [Multiset.map_cons, Multiset.prod_cons]
      change sym2Entry A (Sym2.map g s(0, ⟨v.1 + 2, by omega⟩)) * _ * _ = _
      rw [Sym2.map_mk, hg0, sym2Entry_eq_of_symm hA, h1, hm1, hm2]
      ring

theorem nbStepForward_not_rootEdge (α : CavityDiagram) :
    s(0, 1) ∉ α.nbStepForward.allEdges := by
  let embed : Fin (α.numNonRoot + 2) → Fin (α.numNonRoot + 3) :=
    fun v ↦ if v.1 = 0 then ⟨2, by omega⟩ else if v.1 = 1 then 0 else ⟨v.1 + 1, by omega⟩
  have h1_not_range : ∀ u : Fin (α.numNonRoot + 2), embed u ≠ 1 := by
    intro u h
    dsimp only [embed] at h
    split_ifs at h <;>
      (have hv := congrArg Fin.val h; rw [fin_val_one_of_add_two] at hv
       (try dsimp only at hv); (try simp only [Fin.val_zero] at hv); omega)
  intro hm
  dsimp only [allEdges_eq, nbStepForward] at hm
  have hall : (s(0, ⟨2, by omega⟩) ::ₘ α.edges1.map (Sym2.map embed)) +
        α.edges2.map (Sym2.map embed) =
      s(0, ⟨2, by omega⟩) ::ₘ α.allEdges.map (Sym2.map embed) := by
    simp [allEdges_eq, Multiset.map_add, Multiset.cons_add]
  rw [hall] at hm
  rcases Multiset.mem_cons.mp hm with hEq | hmap
  · have h1mem : (1 : Fin (α.numNonRoot + 3)) ∈ (s(0, ⟨2, by omega⟩) : Sym2 _) :=
      hEq ▸ Sym2.mem_mk_right 0 1
    rw [Sym2.mem_iff] at h1mem
    rcases h1mem with h | h <;>
      (have hv := congrArg Fin.val h; rw [fin_val_one_of_add_two] at hv
       (try dsimp only at hv); (try simp only [Fin.val_zero] at hv); omega)
  · obtain ⟨e, _, heq⟩ := Multiset.mem_map.mp hmap
    have h1mem : (1 : Fin (α.numNonRoot + 3)) ∈ e.map embed := heq ▸ Sym2.mem_mk_right 0 1
    obtain ⟨u, _, hu⟩ := Sym2.mem_map.mp h1mem
    exact h1_not_range u hu

theorem nbStepForward_combExponentCav_le (α : CavityDiagram) :
    α.nbStepForward.combExponentCav ≤ α.combExponentCav + 1 := by
  classical
  dsimp only [combExponentCav_eq, edgeWeight_eq, nbStepForward]
  let embed : Fin (α.numNonRoot + 2) → Fin (α.numNonRoot + 3) :=
    fun v ↦ if v.1 = 0 then ⟨2, by omega⟩ else if v.1 = 1 then 0 else ⟨v.1 + 1, by omega⟩
  have hembed_inj : Function.Injective embed := nbForwardEmbed_inj α.numNonRoot
  let F : CavityDiagram :=
    { numNonRoot := α.numNonRoot + 1
      edges1 := s(0, ⟨2, by omega⟩) ::ₘ α.edges1.map (Sym2.map embed)
      edges2 := α.edges2.map (Sym2.map embed)
      no_isolated_nonroot := α.nbStepForward.no_isolated_nonroot }
  have hall : F.allEdges = s(0, ⟨2, by omega⟩) ::ₘ α.allEdges.map (Sym2.map embed) := by
    dsimp only [allEdges_eq, F]; rw [Multiset.map_add, Multiset.cons_add]
  have hsub : F.isolatedSetCav ⊆
      insert (⟨2, by dsimp only [F]; omega⟩ : Fin (F.numNonRoot + 2))
        (α.isolatedSetCav.image embed) := by
    intro w hw
    have hwlt : w.1 < α.numNonRoot + 3 := w.isLt
    have ⟨hw0, hw1, hwall⟩ := mem_isolatedSetCav.mp hw
    by_cases hw2 : w.1 = 2
    · have hw_eq : w = ⟨2, by dsimp only [F]; omega⟩ := Fin.ext hw2
      rw [hw_eq]; exact Finset.mem_insert_self _ _
    · have hw_ge3 : 3 ≤ w.1 := by
        have h0 : w.1 ≠ 0 := fun h ↦ hw0 (Fin.ext h)
        have h1 : w.1 ≠ 1 := fun h ↦ hw1 (Fin.ext (h.trans (fin_val_one_of_add_two _).symm))
        omega
      let u : Fin (α.numNonRoot + 2) := ⟨w.1 - 1, by omega⟩
      have hu_map : embed u = w := by
        ext; simp [embed, u, show w.1 - 1 ≠ 0 by omega, show w.1 - 1 ≠ 1 by omega]; omega
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, ?_, hu_map⟩)
      refine mem_isolatedSetCav.mpr
        ⟨fun h ↦ by have hv := congrArg Fin.val h; simp [u] at hv; omega,
         fun h ↦ by have hv := congrArg Fin.val h; rw [fin_val_one_of_add_two] at hv
                    dsimp only [u] at hv; omega,
         fun e he hmem ↦ ?_⟩
      have he' : e.map embed ∈ F.allEdges := by
        rw [hall]; exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ he)
      have hmem' : w ∈ e.map embed := Sym2.mem_map.mpr ⟨u, hmem, hu_map⟩
      have hne : e.map embed ≠ s(0, ⟨2, by omega⟩) := fun hEq ↦ by
        rw [hEq, Sym2.mem_iff] at hmem'
        rcases hmem' with h | h
        · exact hw0 h
        · exact hw2 (congrArg Fin.val h)
      rcases hwall (e.map embed) he' hmem' with hd | hc
      · left
        induction e using Sym2.ind with | _ x y =>
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢
        exact hembed_inj hd
      · right
        rw [hall, Multiset.count_cons_of_ne hne,
          Multiset.count_map_eq_count' _ _ (Sym2.map.injective hembed_inj)] at hc
        exact hc
  have hiso : F.isolatedSetCav.card ≤ α.isolatedSetCav.card + 1 :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans
        (by linarith [Finset.card_image_le (f := embed) (s := α.isolatedSetCav)]))
  change ((α.numNonRoot + 1 : ℕ) : ℤ) -
      (((s(0, ⟨2, by omega⟩) ::ₘ α.edges1.map (Sym2.map embed)).card +
        2 * (α.edges2.map (Sym2.map embed)).card : ℕ) : ℤ) +
      (F.isolatedSetCav.card : ℤ) ≤ _
  simp only [Multiset.card_cons, Multiset.card_map]
  omega

theorem nbStepForward_combExponentCav_le_of_not_rootEdge (α : CavityDiagram)
    (hno : s(0, 1) ∉ α.allEdges) :
    α.nbStepForward.combExponentCav ≤ α.combExponentCav := by
  classical
  dsimp only [combExponentCav_eq, edgeWeight_eq, nbStepForward]
  let embed : Fin (α.numNonRoot + 2) → Fin (α.numNonRoot + 3) :=
    fun v ↦ if v.1 = 0 then ⟨2, by omega⟩ else if v.1 = 1 then 0 else ⟨v.1 + 1, by omega⟩
  have hembed_inj : Function.Injective embed := nbForwardEmbed_inj α.numNonRoot
  let F : CavityDiagram :=
    { numNonRoot := α.numNonRoot + 1
      edges1 := s(0, ⟨2, by omega⟩) ::ₘ α.edges1.map (Sym2.map embed)
      edges2 := α.edges2.map (Sym2.map embed)
      no_isolated_nonroot := α.nbStepForward.no_isolated_nonroot }
  have hall : F.allEdges = s(0, ⟨2, by omega⟩) ::ₘ α.allEdges.map (Sym2.map embed) := by
    dsimp only [allEdges_eq, F]; rw [Multiset.map_add, Multiset.cons_add]
  have hnot_in : s(0, ⟨2, by omega⟩) ∉ α.allEdges.map (Sym2.map embed) := by
    intro hm
    obtain ⟨e, he, heq⟩ := Multiset.mem_map.mp hm
    have he_eq : e = s(0, 1) := by
      apply Sym2.map.injective hembed_inj
      rw [heq, Sym2.map_mk]
      have h0 : embed 0 = ⟨2, by omega⟩ := by simp [embed]
      have h1 : embed 1 = 0 := by
        dsimp only [embed]
        rw [ite_eq_right (by rw [fin_val_one_of_add_two]; omega),
          ite_eq_left (fin_val_one_of_add_two _)]
      rw [h0, h1, Sym2.eq_swap]
    exact hno (he_eq ▸ he)
  have h2_not : (⟨2, by dsimp only [F]; omega⟩ : Fin (F.numNonRoot + 2)) ∉ F.isolatedSetCav := by
    intro h2
    have hwall := (mem_isolatedSetCav.mp h2).2.2
    have hmem : s(0, ⟨2, by dsimp only [F]; omega⟩) ∈ F.allEdges := by
      rw [hall]; exact Multiset.mem_cons_self _ _
    rcases hwall _ hmem (Sym2.mem_mk_right _ _) with hd | hc
    · rw [Sym2.mk_isDiag_iff] at hd; have := congrArg Fin.val hd; simp at this
    · rw [hall, Multiset.count_cons_self, Multiset.count_eq_zero.mpr hnot_in] at hc; omega
  have hsub : F.isolatedSetCav ⊆ α.isolatedSetCav.image embed := by
    intro w hw
    have hwlt : w.1 < α.numNonRoot + 3 := w.isLt
    have ⟨hw0, hw1, hwall⟩ := mem_isolatedSetCav.mp hw
    have hw2 : w.1 ≠ 2 := fun h ↦
      h2_not ((Fin.ext h : w = (⟨2, by dsimp only [F]; omega⟩ : Fin (F.numNonRoot + 2))) ▸ hw)
    have hw_ge3 : 3 ≤ w.1 := by
      have h0 : w.1 ≠ 0 := fun h ↦ hw0 (Fin.ext h)
      have h1 : w.1 ≠ 1 := fun h ↦ hw1 (Fin.ext (h.trans (fin_val_one_of_add_two _).symm))
      omega
    let u : Fin (α.numNonRoot + 2) := ⟨w.1 - 1, by omega⟩
    have hu_map : embed u = w := by
      ext; simp [embed, u, show w.1 - 1 ≠ 0 by omega, show w.1 - 1 ≠ 1 by omega]; omega
    refine Finset.mem_image.mpr ⟨u, ?_, hu_map⟩
    refine mem_isolatedSetCav.mpr
      ⟨fun h ↦ by have hv := congrArg Fin.val h; simp [u] at hv; omega,
       fun h ↦ by have hv := congrArg Fin.val h; rw [fin_val_one_of_add_two] at hv
                  dsimp only [u] at hv; omega,
       fun e he hmem ↦ ?_⟩
    have he' : e.map embed ∈ F.allEdges := by
      rw [hall]; exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ he)
    have hmem' : w ∈ e.map embed := Sym2.mem_map.mpr ⟨u, hmem, hu_map⟩
    have hne : e.map embed ≠ s(0, ⟨2, by omega⟩) := fun hEq ↦ by
      rw [hEq, Sym2.mem_iff] at hmem'
      rcases hmem' with h | h
      · exact hw0 h
      · exact hw2 (congrArg Fin.val h)
    rcases hwall (e.map embed) he' hmem' with hd | hc
    · left
      induction e using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢
      exact hembed_inj hd
    · right
      rw [hall, Multiset.count_cons_of_ne hne,
        Multiset.count_map_eq_count' _ _ (Sym2.map.injective hembed_inj)] at hc
      exact hc
  have hiso : F.isolatedSetCav.card ≤ α.isolatedSetCav.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  change ((α.numNonRoot + 1 : ℕ) : ℤ) -
      (((s(0, ⟨2, by omega⟩) ::ₘ α.edges1.map (Sym2.map embed)).card +
        2 * (α.edges2.map (Sym2.map embed)).card : ℕ) : ℤ) +
      (F.isolatedSetCav.card : ℤ) ≤ _
  simp only [Multiset.card_cons, Multiset.card_map]
  omega

theorem nbStepCollide_combExponentCav_le (α : CavityDiagram) (v : Fin α.numNonRoot) :
    (α.nbStepCollide v).combExponentCav ≤ α.combExponentCav := by
  classical
  dsimp only [combExponentCav_eq, edgeWeight_eq, nbStepCollide]
  let v' : Fin (α.numNonRoot + 2) := ⟨v.1 + 2, by omega⟩
  let perm : Equiv.Perm (Fin (α.numNonRoot + 2)) :=
    (Equiv.swap (0 : Fin (α.numNonRoot + 2)) 1).trans (Equiv.swap 1 v')
  let C : CavityDiagram :=
    { numNonRoot := α.numNonRoot
      edges1 := s(0, v') ::ₘ α.edges1.map (Sym2.map perm)
      edges2 := α.edges2.map (Sym2.map perm)
      no_isolated_nonroot := (α.nbStepCollide v).no_isolated_nonroot }
  have hall : C.allEdges = s(0, v') ::ₘ α.allEdges.map (Sym2.map perm) := by
    dsimp only [allEdges_eq, C]; rw [Multiset.map_add, Multiset.cons_add]
  have hsub : C.isolatedSetCav ⊆ insert v' α.isolatedSetCav := by
    intro w hw
    have ⟨hw0, hw1, hwall⟩ := mem_isolatedSetCav.mp hw
    by_cases hwv : w = v'
    · rw [hwv]; exact Finset.mem_insert_self v' _
    · refine Finset.mem_insert_of_mem ?_
      have hpw : perm w = w := by
        simp [perm, Equiv.swap_apply_of_ne_of_ne hw0 hw1,
          Equiv.swap_apply_of_ne_of_ne hw1 hwv]
      refine mem_isolatedSetCav.mpr ⟨hw0, hw1, fun e he hmem ↦ ?_⟩
      have he' : e.map perm ∈ C.allEdges := by
        rw [hall]; exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ he)
      have hmem' : w ∈ e.map perm := Sym2.mem_map.mpr ⟨w, hmem, hpw⟩
      have hne : e.map perm ≠ s(0, v') := fun hEq ↦ by
        rw [hEq, Sym2.mem_iff] at hmem'
        exact hmem'.elim hw0 hwv
      rcases hwall (e.map perm) he' hmem' with hd | hc
      · left
        induction e using Sym2.ind with | _ x y =>
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢
        exact perm.injective hd
      · right
        rw [hall, Multiset.count_cons_of_ne hne,
          Multiset.count_map_eq_count' _ _ (Sym2.map.injective perm.injective)] at hc
        exact hc
  have hiso : C.isolatedSetCav.card ≤ α.isolatedSetCav.card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le v' α.isolatedSetCav)
  change (α.numNonRoot : ℤ) -
      (((s(0, v') ::ₘ α.edges1.map (Sym2.map perm)).card +
        2 * (α.edges2.map (Sym2.map perm)).card : ℕ) : ℤ) +
      (C.isolatedSetCav.card : ℤ) ≤ _
  simp only [Multiset.card_cons, Multiset.card_map]
  omega

theorem nbStepCollide_combExponentCav_le_sub_one_of_not_rootEdge (α : CavityDiagram)
    (v : Fin α.numNonRoot) (hno : s(0, 1) ∉ α.allEdges) :
    (α.nbStepCollide v).combExponentCav ≤ α.combExponentCav - 1 := by
  classical
  dsimp only [combExponentCav_eq, edgeWeight_eq, nbStepCollide]
  let v' : Fin (α.numNonRoot + 2) := ⟨v.1 + 2, by omega⟩
  let perm : Equiv.Perm (Fin (α.numNonRoot + 2)) :=
    (Equiv.swap (0 : Fin (α.numNonRoot + 2)) 1).trans (Equiv.swap 1 v')
  let C : CavityDiagram :=
    { numNonRoot := α.numNonRoot
      edges1 := s(0, v') ::ₘ α.edges1.map (Sym2.map perm)
      edges2 := α.edges2.map (Sym2.map perm)
      no_isolated_nonroot := (α.nbStepCollide v).no_isolated_nonroot }
  have hall : C.allEdges = s(0, v') ::ₘ α.allEdges.map (Sym2.map perm) := by
    dsimp only [allEdges_eq, C]; rw [Multiset.map_add, Multiset.cons_add]
  have h01 : (0 : Fin (α.numNonRoot + 2)) ≠ 1 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [fin_val_one_of_add_two] at hv; simp at hv
  have hp0 : perm 0 = v' := by simp [perm]
  have hp1 : perm 1 = 0 := by
    dsimp only [perm]; rw [Equiv.trans_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h01
        (fun h ↦ by have hv := congrArg Fin.val h; simp [v'] at hv)]
  have hnot_in : s(0, v') ∉ α.allEdges.map (Sym2.map perm) := by
    intro hm
    obtain ⟨e, he, heq⟩ := Multiset.mem_map.mp hm
    have he_eq : e = s(0, 1) := by
      apply Sym2.map.injective perm.injective
      rw [heq, Sym2.map_mk, hp0, hp1, Sym2.eq_swap]
    exact hno (he_eq ▸ he)
  have hv'_not : v' ∉ C.isolatedSetCav := by
    intro hv'
    have hwall := (mem_isolatedSetCav.mp hv').2.2
    have hmem : s(0, v') ∈ C.allEdges := by
      rw [hall]; exact Multiset.mem_cons_self _ _
    rcases hwall _ hmem (Sym2.mem_mk_right _ _) with hd | hc
    · rw [Sym2.mk_isDiag_iff] at hd; have := congrArg Fin.val hd; simp [v'] at this
    · rw [hall, Multiset.count_cons_self, Multiset.count_eq_zero.mpr hnot_in] at hc; omega
  have hsub : C.isolatedSetCav ⊆ α.isolatedSetCav := by
    intro w hw
    have ⟨hw0, hw1, hwall⟩ := mem_isolatedSetCav.mp hw
    have hwv : w ≠ v' := fun h ↦ hv'_not (h ▸ hw)
    have hpw : perm w = w := by
      simp [perm, Equiv.swap_apply_of_ne_of_ne hw0 hw1, Equiv.swap_apply_of_ne_of_ne hw1 hwv]
    refine mem_isolatedSetCav.mpr ⟨hw0, hw1, fun e he hmem ↦ ?_⟩
    have he' : e.map perm ∈ C.allEdges := by
      rw [hall]; exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ he)
    have hmem' : w ∈ e.map perm := Sym2.mem_map.mpr ⟨w, hmem, hpw⟩
    have hne : e.map perm ≠ s(0, v') := fun hEq ↦ by
      rw [hEq, Sym2.mem_iff] at hmem'
      exact hmem'.elim hw0 hwv
    rcases hwall (e.map perm) he' hmem' with hd | hc
    · left
      induction e using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢
      exact perm.injective hd
    · right
      rw [hall, Multiset.count_cons_of_ne hne,
        Multiset.count_map_eq_count' _ _ (Sym2.map.injective perm.injective)] at hc
      exact hc
  have hiso : C.isolatedSetCav.card ≤ α.isolatedSetCav.card := Finset.card_le_card hsub
  change (α.numNonRoot : ℤ) -
      (((s(0, v') ::ₘ α.edges1.map (Sym2.map perm)).card +
        2 * (α.edges2.map (Sym2.map perm)).card : ℕ) : ℤ) +
      (C.isolatedSetCav.card : ℤ) ≤ _
  simp only [Multiset.card_cons, Multiset.card_map]
  omega

/-- Embed a `VectorDiagram` into a `CavityDiagram` by keeping root `0` and adding an isolated
second root `1` (no edges touching `1`). -/
@[expose] def ofVectorDiagram (α : VectorDiagram) : CavityDiagram :=
  let lift : Fin (α.numNonRoot + 1) → Fin (α.numNonRoot + 2) :=
    fun v ↦ if v.1 = 0 then 0 else ⟨v.1 + 1, by omega⟩
  { numNonRoot := α.numNonRoot
    edges1 := α.edges1.map (Sym2.map lift)
    edges2 := α.edges2.map (Sym2.map lift)
    no_isolated_nonroot := fun w hw0 hw1 ↦ by
      have hw_ge2 : 2 ≤ w.1 := by
        have h0 : w.1 ≠ 0 := fun h ↦ hw0 (Fin.ext h)
        have h1 : w.1 ≠ 1 := fun h ↦ hw1 (Fin.ext (h.trans (fin_val_one_of_add_two _).symm))
        omega
      let u : Fin (α.numNonRoot + 1) := ⟨w.1 - 1, by omega⟩
      have hu0 : u ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [u] at this; omega
      obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot u hu0
      have hlift_u : lift u = w := by
        ext; simp [lift, u, show w.1 - 1 ≠ 0 by omega]; omega
      refine ⟨e.map lift, ?_, Sym2.mem_map.mpr ⟨u, hmem, hlift_u⟩⟩
      rcases Multiset.mem_add.mp he with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h1))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h2)) }

theorem ofVectorDiagram_numNonRoot (α : VectorDiagram) :
    (ofVectorDiagram α).numNonRoot = α.numNonRoot := rfl

theorem ofVectorDiagram_edges1 (α : VectorDiagram) :
    (ofVectorDiagram α).edges1 =
      α.edges1.map (Sym2.map fun v : Fin (α.numNonRoot + 1) ↦
        if v.1 = 0 then (0 : Fin (α.numNonRoot + 2)) else ⟨v.1 + 1, by omega⟩) := rfl

theorem ofVectorDiagram_edges2 (α : VectorDiagram) :
    (ofVectorDiagram α).edges2 =
      α.edges2.map (Sym2.map fun v : Fin (α.numNonRoot + 1) ↦
        if v.1 = 0 then (0 : Fin (α.numNonRoot + 2)) else ⟨v.1 + 1, by omega⟩) := rfl

/-- Pin a non-root vertex `v` of a `VectorDiagram` to become the second root `1` of a
`CavityDiagram`. -/
@[expose] def pinNonRoot (α : VectorDiagram) (v : Fin α.numNonRoot) : CavityDiagram :=
  let sw : Equiv.Perm (Fin (α.numNonRoot + 1)) :=
    Equiv.swap ⟨1, by have := v.isLt; omega⟩ ⟨v.1 + 1, by omega⟩
  { numNonRoot := α.numNonRoot - 1
    edges1 := α.edges1.map (Sym2.map fun u ↦ ⟨(sw u).1, by have := v.isLt; omega⟩)
    edges2 := α.edges2.map (Sym2.map fun u ↦ ⟨(sw u).1, by have := v.isLt; omega⟩)
    no_isolated_nonroot := fun w hw0 _ ↦ by
      have hvlt := v.isLt
      let w' : Fin (α.numNonRoot + 1) := ⟨w.1, by omega⟩
      let u := sw.symm w'
      have hu0 : u ≠ 0 := by
        intro h
        have h1 : sw u = 0 := by
          rw [h]; exact Equiv.swap_apply_of_ne_of_ne
            (fun h0 ↦ by have := congrArg Fin.val h0; simp at this)
            (fun h0 ↦ by have := congrArg Fin.val h0; simp at this)
        have h2 : w' = 0 := by simpa [u] using h1
        have hv : w.1 = 0 := congrArg Fin.val h2
        exact hw0 (Fin.ext hv)
      obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot u hu0
      have hmap : (⟨(sw u).1, by omega⟩ : Fin ((α.numNonRoot - 1) + 2)) = w := by
        ext; simp [u, w']
      refine ⟨e.map (fun x ↦ ⟨(sw x).1, by omega⟩), ?_, Sym2.mem_map.mpr ⟨u, hmem, hmap⟩⟩
      rcases Multiset.mem_add.mp he with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h1))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h2)) }

theorem evalVector_eq_ofVectorDiagram_add_pinNonRoot (α : VectorDiagram) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) :
    α.evalVector A i =
      (ofVectorDiagram α).evalCavity A i j +
        ∑ v : Fin α.numNonRoot, (pinNonRoot α v).evalCavity A i j := by
  classical
  let lift : Fin (α.numNonRoot + 1) → Fin (α.numNonRoot + 2) :=
    fun v ↦ if v.1 = 0 then 0 else ⟨v.1 + 1, by omega⟩
  have hlift_inj : Function.Injective lift := by
    intro x y hxy
    dsimp only [lift] at hxy
    split_ifs at hxy <;>
      (have hv := congrArg Fin.val hxy; (try dsimp only at hv)
       (try simp only [Fin.val_zero] at hv); exact Fin.ext (by omega))
  let liftEmb : Fin (α.numNonRoot + 1) ↪ Fin (α.numNonRoot + 2) := ⟨lift, hlift_inj⟩
  simp only [VectorDiagram.evalVector_eq]
  let S_all := Finset.univ.filter (fun f : Fin (α.numNonRoot + 1) ↪ Fin n ↦ f 0 = i)
  let S_out := S_all.filter (fun f ↦ ∀ v : Fin α.numNonRoot, f ⟨v.1 + 1, by omega⟩ ≠ j)
  let S_in := S_all.filter (fun f ↦ ∃ v : Fin α.numNonRoot, f ⟨v.1 + 1, by omega⟩ = j)
  have hpart : ∑ f ∈ S_all,
        (α.edges1.map fun e ↦ sym2Entry A (e.map f)).prod *
        (α.edges2.map fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹).prod =
      (∑ f ∈ S_out, (α.edges1.map fun e ↦ sym2Entry A (e.map f)).prod *
        (α.edges2.map fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹).prod) +
      (∑ f ∈ S_in, (α.edges1.map fun e ↦ sym2Entry A (e.map f)).prod *
        (α.edges2.map fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹).prod) := by
    have hdisj : Disjoint S_out S_in := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hf2).2
      exact (Finset.mem_filter.mp hf1).2 v hv
    have hunion : S_all = S_out ∪ S_in := by
      ext f; simp only [S_out, S_in, Finset.mem_union, Finset.mem_filter]
      by_cases h : ∃ v : Fin α.numNonRoot, f ⟨v.1 + 1, by omega⟩ = j
      · simp [h]
      · push Not at h; simp [h]
    rw [hunion, Finset.sum_union hdisj]
  rw [hpart]
  congr 1
  · dsimp only [evalCavity_eq, ofVectorDiagram]
    symm
    have hlift0 : lift 0 = 0 := by simp [lift]
    refine Finset.sum_bij (fun g _ ↦ liftEmb.trans g) ?_ ?_ ?_ ?_
    · intro g hg
      have ⟨hg0, hg1⟩ := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change g (lift 0) = i; rw [hlift0]; exact hg0
      · intro v hv
        change g (lift ⟨v.1 + 1, by omega⟩) = j at hv
        have hlv : lift ⟨v.1 + 1, by omega⟩ = ⟨v.1 + 2, by omega⟩ := by
          dsimp only [lift]; rw [ite_eq_right (by omega)]
        rw [hlv] at hv
        have hv' := congrArg Fin.val (g.injective (hv.trans hg1.symm))
        rw [fin_val_one_of_add_two] at hv'; dsimp only at hv'; omega
    · intro g₁ hg₁ g₂ hg₂ hEq
      have ⟨h10, h11⟩ := (Finset.mem_filter.mp hg₁).2
      have ⟨h20, h21⟩ := (Finset.mem_filter.mp hg₂).2
      refine Function.Embedding.ext fun w ↦ ?_
      by_cases hw0 : w.1 = 0
      · have hw : w = 0 := Fin.ext hw0; rw [hw]; exact h10.trans h20.symm
      · by_cases hw1 : w.1 = 1
        · have hw : w = 1 := Fin.ext (hw1.trans (fin_val_one_of_add_two _).symm)
          rw [hw]; exact h11.trans h21.symm
        · have h := congrArg (fun f : Fin (α.numNonRoot + 1) ↪ Fin n ↦ f ⟨w.1 - 1, by omega⟩) hEq
          have hw_eq : liftEmb ⟨w.1 - 1, by omega⟩ = w := by
            ext; simp [liftEmb, lift, show w.1 - 1 ≠ 0 by omega]; omega
          simpa [hw_eq] using h
    · intro f hf
      have ⟨hfS, hf_no⟩ := Finset.mem_filter.mp hf
      have hf0 : f 0 = i := (Finset.mem_filter.mp hfS).2
      let gfun : Fin (α.numNonRoot + 2) → Fin n := fun w ↦
        if w.1 = 0 then i else if w.1 = 1 then j else f ⟨w.1 - 1, by omega⟩
      have hg_inj : Function.Injective gfun := by
        intro x y hxy
        dsimp only [gfun] at hxy
        split_ifs at hxy with hx0 hx1 hy0 hy1 <;> first
          | exact Fin.ext (by omega)
          | (have h := congrArg Fin.val (f.injective (hf0.trans hxy))
             dsimp only at h; simp only [Fin.val_zero] at h; omega)
          | (have h := congrArg Fin.val (f.injective (hf0.trans hxy.symm))
             dsimp only at h; simp only [Fin.val_zero] at h; omega)
          | (exact absurd hxy.symm (by
              have h := hf_no ⟨y.1 - 2, by omega⟩
              have heq : (⟨y.1 - 2 + 1, by omega⟩ : Fin (α.numNonRoot + 1)) =
                ⟨y.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rwa [heq] at h))
          | (exact absurd hxy (by
              have h := hf_no ⟨x.1 - 2, by omega⟩
              have heq : (⟨x.1 - 2 + 1, by omega⟩ : Fin (α.numNonRoot + 1)) =
                ⟨x.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rwa [heq] at h))
          | (have h := congrArg Fin.val (f.injective hxy)
             dsimp only at h; exact Fin.ext (by omega))
      have hg0 : gfun 0 = i := by simp [gfun]
      have hg1 : gfun 1 = j := by
        dsimp only [gfun]
        rw [ite_eq_right (by rw [fin_val_one_of_add_two]; omega),
          ite_eq_left (fin_val_one_of_add_two _)]
      refine ⟨⟨gfun, hg_inj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg0, hg1⟩, ?_⟩
      refine Function.Embedding.ext fun u ↦ ?_
      by_cases hu0 : u.1 = 0
      · have hu : u = 0 := Fin.ext hu0; rw [hu]; change gfun (lift 0) = f 0; rw [hlift0, hg0, hf0]
      · change gfun (lift u) = f u
        have hlu : lift u = ⟨u.1 + 1, by omega⟩ := by
          dsimp only [lift]; rw [ite_eq_right hu0]
        rw [hlu]; dsimp only [gfun]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact congrArg f (Fin.ext (by dsimp only; omega))
    · intro g _
      rw [Multiset.map_map, Multiset.map_map]
      congr 1
      · congr 1; refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ x y => rfl
      · congr 1; refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ x y => rfl
  · let sw (v : Fin α.numNonRoot) : Equiv.Perm (Fin (α.numNonRoot + 1)) :=
      Equiv.swap ⟨1, by have := v.isLt; omega⟩ ⟨v.1 + 1, by omega⟩
    let toEmb (v : Fin α.numNonRoot) : Fin (α.numNonRoot + 1) ↪ Fin ((α.numNonRoot - 1) + 2) :=
      ⟨fun u ↦ ⟨(sw v u).1, by have := v.isLt; omega⟩, fun x y hxy ↦ by
        have hv : (sw v x).1 = (sw v y).1 :=
          congrArg (Fin.val : Fin ((α.numNonRoot - 1) + 2) → ℕ) hxy
        exact (sw v).injective (Fin.ext hv)⟩
    have hPinRHS : ∑ v : Fin α.numNonRoot, (pinNonRoot α v).evalCavity A i j =
        ∑ p ∈ (Finset.univ : Finset (Fin α.numNonRoot)).sigma
          (fun _ ↦ Finset.univ.filter
            (fun g : Fin ((α.numNonRoot - 1) + 2) ↪ Fin n ↦ g 0 = i ∧ g 1 = j)),
          ((α.edges1.map (Sym2.map (toEmb p.1))).map fun e ↦ sym2Entry A (e.map p.2)).prod *
          ((α.edges2.map (Sym2.map (toEmb p.1))).map
            fun e ↦ sym2Entry A (e.map p.2) ^ 2 - (n : ℝ)⁻¹).prod := by
      dsimp only [evalCavity_eq, pinNonRoot, toEmb, sw]
      exact Finset.sum_sigma' Finset.univ
        (fun _ : Fin α.numNonRoot ↦ Finset.univ.filter
          (fun g : Fin ((α.numNonRoot - 1) + 2) ↪ Fin n ↦ g 0 = i ∧ g 1 = j))
        (fun v g ↦
          ((α.edges1.map (Sym2.map (toEmb v))).map fun e ↦ sym2Entry A (e.map g)).prod *
          ((α.edges2.map (Sym2.map (toEmb v))).map
            fun e ↦ sym2Entry A (e.map g) ^ 2 - (n : ℝ)⁻¹).prod)
    rw [hPinRHS]
    symm
    have hv1_all : ∀ v : Fin α.numNonRoot, toEmb v ⟨v.1 + 1, by omega⟩ = 1 := fun v ↦ by
      apply Fin.ext
      rw [fin_val_one_of_add_two]
      change (sw v ⟨v.1 + 1, by omega⟩).1 = 1
      dsimp only [sw]; rw [Equiv.swap_apply_right]
    refine Finset.sum_bij (fun p _ ↦ (toEmb p.1).trans p.2) ?_ ?_ ?_ ?_
    · rintro ⟨v, g⟩ hp
      have ⟨hg0, hg1⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      have h0 : toEmb v 0 = 0 := by
        apply Fin.ext
        change (sw v 0).1 = 0
        have hvlt := v.isLt
        have hne1 : (0 : Fin (α.numNonRoot + 1)) ≠ ⟨1, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; simp at hv
        have hnev : (0 : Fin (α.numNonRoot + 1)) ≠ ⟨v.1 + 1, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; simp at hv
        dsimp only [sw]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hnev]; rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ⟨v, ?_⟩⟩
      · simp [h0, hg0]
      · simp [hv1_all v, hg1]
    · rintro ⟨v₁, g₁⟩ hp₁ ⟨v₂, g₂⟩ hp₂ hEq
      have ⟨_, h11⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
      have ⟨_, h21⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
      have hv_eq : v₁ = v₂ := by
        have h1 := congrArg (fun f : Fin (α.numNonRoot + 1) ↪ Fin n ↦ f ⟨v₁.1 + 1, by omega⟩) hEq
        simp only [Function.Embedding.trans_apply, hv1_all v₁, h11] at h1
        have h2 := g₂.injective (h21.trans h1)
        have h3 := (toEmb v₂).injective (h2.symm.trans (hv1_all v₂).symm)
        have h4 := congrArg Fin.val h3; dsimp only at h4
        exact Fin.ext (by omega)
      subst hv_eq
      have hvlt := v₁.isLt
      have hg_eq : g₁ = g₂ := by
        refine Function.Embedding.ext fun w ↦ ?_
        let u : Fin (α.numNonRoot + 1) := (sw v₁).symm ⟨w.1, by omega⟩
        have hu : toEmb v₁ u = w := by
          apply Fin.ext; change (sw v₁ ((sw v₁).symm ⟨w.1, by omega⟩)).1 = w.1
          rw [Equiv.apply_symm_apply]
        have h := congrArg (fun f : Fin (α.numNonRoot + 1) ↪ Fin n ↦ f u) hEq
        simpa [hu] using h
      subst hg_eq; rfl
    · intro f hf
      have ⟨hfS, v, hv⟩ := Finset.mem_filter.mp hf
      have hf0 : f 0 = i := (Finset.mem_filter.mp hfS).2
      have hvlt := v.isLt
      let invEmb : Fin ((α.numNonRoot - 1) + 2) ↪ Fin (α.numNonRoot + 1) :=
        ⟨fun w ↦ (sw v).symm ⟨w.1, by omega⟩, fun x y hxy ↦ by
          have hv' : x.1 = y.1 :=
            congrArg (Fin.val : Fin (α.numNonRoot + 1) → ℕ) ((sw v).symm.injective hxy)
          exact Fin.ext hv'⟩
      let g : Fin ((α.numNonRoot - 1) + 2) ↪ Fin n := invEmb.trans f
      have h0 : invEmb 0 = 0 := by
        change (sw v).symm 0 = 0
        dsimp only [sw]
        rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ by have := congrArg Fin.val h; simp at this)
          (fun h ↦ by have := congrArg Fin.val h; simp at this)]
      have h1 : invEmb 1 = ⟨v.1 + 1, by omega⟩ := by
        change (sw v).symm ⟨(1 : Fin ((α.numNonRoot - 1) + 2)).1, by omega⟩ = _
        have h1eq : (⟨(1 : Fin ((α.numNonRoot - 1) + 2)).1, by omega⟩ :
            Fin (α.numNonRoot + 1)) = ⟨1, by omega⟩ :=
          Fin.ext (fin_val_one_of_add_two _)
        rw [h1eq]; dsimp only [sw]; rw [Equiv.symm_swap, Equiv.swap_apply_left]
      refine ⟨⟨v, g⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩, ?_⟩
      · simp [g, h0, hf0]
      · simp [g, h1, hv]
      · refine Function.Embedding.ext fun u ↦ ?_
        change f ((sw v).symm ⟨(sw v u).1, by omega⟩) = f u
        have hEqU : (⟨(sw v u).1, by omega⟩ : Fin (α.numNonRoot + 1)) = sw v u := Fin.ext rfl
        rw [hEqU, Equiv.symm_apply_apply]
    · rintro ⟨v, g⟩ _
      rw [Multiset.map_map, Multiset.map_map]
      congr 1
      · congr 1; refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ x y => rfl
      · congr 1; refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ x y => rfl

theorem ofVectorDiagram_not_rootEdge (α : VectorDiagram) :
    s(0, 1) ∉ (ofVectorDiagram α).allEdges := by
  let lift : Fin (α.numNonRoot + 1) → Fin (α.numNonRoot + 2) :=
    fun v ↦ if v.1 = 0 then 0 else ⟨v.1 + 1, by omega⟩
  have h1_not : ∀ u, lift u ≠ 1 := by
    intro u h; dsimp only [lift] at h
    split_ifs at h <;>
      (have hv := congrArg Fin.val h; rw [fin_val_one_of_add_two] at hv
       (try dsimp only at hv); (try simp only [Fin.val_zero] at hv); omega)
  intro hm
  dsimp only [allEdges_eq, ofVectorDiagram] at hm
  have hall : α.edges1.map (Sym2.map lift) + α.edges2.map (Sym2.map lift) =
      α.allEdges.map (Sym2.map lift) := by
    simp [VectorDiagram.allEdges_eq, Multiset.map_add]
  rw [hall] at hm
  obtain ⟨e, _, heq⟩ := Multiset.mem_map.mp hm
  have hmem : (1 : Fin (α.numNonRoot + 2)) ∈ e.map lift := heq ▸ Sym2.mem_mk_right 0 1
  obtain ⟨u, _, hu⟩ := Sym2.mem_map.mp hmem
  exact h1_not u hu

theorem ofVectorDiagram_combExponentCav (α : VectorDiagram) :
    (ofVectorDiagram α).combExponentCav = α.combExponent := by
  classical
  dsimp only [combExponentCav_eq, VectorDiagram.combExponent_eq, edgeWeight_eq,
    VectorDiagram.edgeWeight_eq,
    ofVectorDiagram]
  let lift : Fin (α.numNonRoot + 1) → Fin (α.numNonRoot + 2) :=
    fun v ↦ if v.1 = 0 then 0 else ⟨v.1 + 1, by omega⟩
  have hlift_inj : Function.Injective lift := by
    intro x y hxy; dsimp only [lift] at hxy
    split_ifs at hxy <;>
      (have hv := congrArg Fin.val hxy; (try dsimp only at hv)
       (try simp only [Fin.val_zero] at hv); exact Fin.ext (by omega))
  let O : CavityDiagram :=
    { numNonRoot := α.numNonRoot
      edges1 := α.edges1.map (Sym2.map lift)
      edges2 := α.edges2.map (Sym2.map lift)
      no_isolated_nonroot := (ofVectorDiagram α).no_isolated_nonroot }
  have hall : O.allEdges = α.allEdges.map (Sym2.map lift) := by
    simp [allEdges_eq, VectorDiagram.allEdges_eq, O, Multiset.map_add]
  have hiso : O.isolatedSetCav.card = α.isolatedSet.card := by
    refine Finset.card_bij (fun w _ ↦ ⟨w.1 - 1, by have := w.isLt; dsimp only [O] at this; omega⟩)
      ?_ ?_ ?_
    · intro w hw
      have hwlt : w.1 < α.numNonRoot + 2 := w.isLt
      have ⟨hw0, hw1, hwall⟩ := mem_isolatedSetCav.mp hw
      have hw_ge2 : 2 ≤ w.1 := by
        have h0 : w.1 ≠ 0 := fun h ↦ hw0 (Fin.ext h)
        have h1 : w.1 ≠ 1 := fun h ↦ hw1 (Fin.ext (h.trans (fin_val_one_of_add_two _).symm))
        omega
      let u : Fin (α.numNonRoot + 1) := ⟨w.1 - 1, by omega⟩
      have hu_map : lift u = w := by ext; simp [lift, u, show w.1 - 1 ≠ 0 by omega]; omega
      simp only [VectorDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega, fun e he hmem ↦ ?_⟩
      have he' : e.map lift ∈ O.allEdges := by
        rw [hall]; exact Multiset.mem_map_of_mem _ he
      have hmem' : w ∈ e.map lift := Sym2.mem_map.mpr ⟨u, hmem, hu_map⟩
      rcases hwall (e.map lift) he' hmem' with hd | hc
      · left
        induction e using Sym2.ind with | _ x y =>
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢
        exact hlift_inj hd
      · right
        rw [hall, Multiset.count_map_eq_count' _ _ (Sym2.map.injective hlift_inj)] at hc
        exact hc
    · intro w₁ hw₁ w₂ hw₂ hEq
      have h1 := mem_isolatedSetCav.mp hw₁
      have h2 := mem_isolatedSetCav.mp hw₂
      have hw1 : 2 ≤ w₁.1 := by
        have a : w₁.1 ≠ 0 := fun h ↦ h1.1 (Fin.ext h)
        have b : w₁.1 ≠ 1 := fun h ↦ h1.2.1 (Fin.ext (h.trans (fin_val_one_of_add_two _).symm))
        omega
      have hw2 : 2 ≤ w₂.1 := by
        have a : w₂.1 ≠ 0 := fun h ↦ h2.1 (Fin.ext h)
        have b : w₂.1 ≠ 1 := fun h ↦ h2.2.1 (Fin.ext (h.trans (fin_val_one_of_add_two _).symm))
        omega
      have hv := congrArg Fin.val hEq; dsimp only at hv; exact Fin.ext (by omega)
    · intro u hu
      simp only [VectorDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have ⟨hu0, huall⟩ := hu
      have hu_ge1 : 1 ≤ u.1 := by have : u.1 ≠ 0 := fun h ↦ hu0 (Fin.ext h); omega
      have hlu : lift u = ⟨u.1 + 1, by omega⟩ := by
        dsimp only [lift]; rw [ite_eq_right (by omega)]
      refine ⟨lift u, mem_isolatedSetCav.mpr
        ⟨fun h ↦ by rw [hlu] at h; have hv := congrArg Fin.val h; simp at hv,
         fun h ↦ by
           rw [hlu] at h; have hv := congrArg Fin.val h
           rw [fin_val_one_of_add_two] at hv; dsimp only at hv; omega,
         fun e' he' hmem' ↦ ?_⟩, by apply Fin.ext; rw [hlu]; dsimp only; omega⟩
      rw [hall] at he'
      obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp he'
      have hmem : u ∈ e := by
        obtain ⟨z, hz, hz_eq⟩ := Sym2.mem_map.mp hmem'
        rwa [hlift_inj hz_eq] at hz
      rcases huall e he hmem with hd | hc
      · left; induction e using Sym2.ind with | _ x y =>
        rw [Sym2.mk_isDiag_iff] at hd; subst hd; rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
      · right; rw [hall, Multiset.count_map_eq_count' _ _ (Sym2.map.injective hlift_inj)]; exact hc
  change (α.numNonRoot : ℤ) -
      (((α.edges1.map (Sym2.map lift)).card + 2 * (α.edges2.map (Sym2.map lift)).card : ℕ) : ℤ) +
      (O.isolatedSetCav.card : ℤ) = _
  simp only [Multiset.card_map, hiso]

theorem pinNonRoot_combExponentCav_le (α : VectorDiagram) (v : Fin α.numNonRoot) :
    (pinNonRoot α v).combExponentCav ≤ α.combExponent - 1 := by
  classical
  have hvlt := v.isLt
  dsimp only [combExponentCav_eq, VectorDiagram.combExponent_eq, edgeWeight_eq,
    VectorDiagram.edgeWeight_eq,
    pinNonRoot]
  let sw : Equiv.Perm (Fin (α.numNonRoot + 1)) :=
    Equiv.swap ⟨1, by omega⟩ ⟨v.1 + 1, by omega⟩
  let toEmbFun : Fin (α.numNonRoot + 1) → Fin ((α.numNonRoot - 1) + 2) :=
    fun u ↦ ⟨(sw u).1, by omega⟩
  have htoEmb_inj : Function.Injective toEmbFun := fun x y hxy ↦ by
    have hv : (sw x).1 = (sw y).1 :=
      congrArg (Fin.val : Fin ((α.numNonRoot - 1) + 2) → ℕ) hxy
    exact sw.injective (Fin.ext hv)
  let P : CavityDiagram :=
    { numNonRoot := α.numNonRoot - 1
      edges1 := α.edges1.map (Sym2.map toEmbFun)
      edges2 := α.edges2.map (Sym2.map toEmbFun)
      no_isolated_nonroot := (pinNonRoot α v).no_isolated_nonroot }
  have hall : P.allEdges = α.allEdges.map (Sym2.map toEmbFun) := by
    simp [allEdges_eq, VectorDiagram.allEdges_eq, P, Multiset.map_add]
  have hsub : P.isolatedSetCav ⊆ α.isolatedSet.image toEmbFun := by
    intro w hw
    have hwlt : w.1 < α.numNonRoot + 1 := by have := w.isLt; dsimp only [P] at this; omega
    have ⟨hw0, _, hwall⟩ := mem_isolatedSetCav.mp hw
    let u : Fin (α.numNonRoot + 1) := sw.symm ⟨w.1, hwlt⟩
    have hu_map : toEmbFun u = w := by
      apply Fin.ext; change (sw (sw.symm ⟨w.1, hwlt⟩)).1 = w.1
      rw [Equiv.apply_symm_apply]
    have hu0 : u ≠ 0 := by
      intro h
      have h1 : toEmbFun u = 0 := by
        rw [h]; apply Fin.ext; change (sw 0).1 = 0
        dsimp only [sw]
        rw [Equiv.swap_apply_of_ne_of_ne
          (fun h0 ↦ by have hv := congrArg Fin.val h0; simp at hv)
          (fun h0 ↦ by have hv := congrArg Fin.val h0; simp at hv)]; rfl
      exact hw0 (hu_map.symm.trans h1)
    refine Finset.mem_image.mpr ⟨u, ?_, hu_map⟩
    simp only [VectorDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hu0, fun e he hmem ↦ ?_⟩
    have he' : e.map toEmbFun ∈ P.allEdges := by
      rw [hall]; exact Multiset.mem_map_of_mem _ he
    have hmem' : w ∈ e.map toEmbFun := Sym2.mem_map.mpr ⟨u, hmem, hu_map⟩
    rcases hwall (e.map toEmbFun) he' hmem' with hd | hc
    · left
      induction e using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢
      exact htoEmb_inj hd
    · right
      rw [hall, Multiset.count_map_eq_count' _ _ (Sym2.map.injective htoEmb_inj)] at hc
      exact hc
  have hiso : P.isolatedSetCav.card ≤ α.isolatedSet.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  change ((α.numNonRoot - 1 : ℕ) : ℤ) -
      (((α.edges1.map (Sym2.map toEmbFun)).card +
        2 * (α.edges2.map (Sym2.map toEmbFun)).card : ℕ) : ℤ) +
      (P.isolatedSetCav.card : ℤ) ≤ _
  simp only [Multiset.card_map]
  omega

end CavityDiagram

end Papers.arxiv_2404_07881
