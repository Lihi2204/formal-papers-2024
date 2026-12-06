module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich,
   Abraham M. Illickan, "Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves
   with Bounded Curvature", arXiv:2410.12083, https://arxiv.org/abs/2410.12083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
public import PaperLib.Combinatorics.StructuralDecomposition.ConvexPolygonGeometry
public import PaperLib.Combinatorics.StructuralDecomposition.ConvexDrawingGraph

/-!
# Face Cycles and Euler Sign-Change Counting on Planar Maps

Develops the combinatorial face-cycle API (`faceLen`, `faceCycle`, `outerCycle`, `interiorFaces`)
and the exact Euler sign-change count (`vertexSignChanges`, `faceExtrema`, `euler_sign_change_eq`)
on `2`-vertex-connected combinatorial planar maps `SimpleGraph.PlanarMap`.
-/

public section

open SimpleGraph Equiv Equiv.Perm Finset Set

namespace Papers.arxiv_2410_12083

/-! ### 1. Face Cycles of a `2`-Connected Combinatorial Planar Map -/

section PlanarMapFaces

variable {V : Type*}

/-- Length of the face orbit of a dart `d` in a planar map `M`. -/
@[expose] noncomputable def faceLen {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) : ℕ :=
  Function.minimalPeriod M.facePerm d

/-- Explicit characterization of `faceLen` as the minimal period of `M.facePerm` at `d`. -/
lemma faceLen_eq_minimalPeriod {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) :
    faceLen M d = Function.minimalPeriod M.facePerm d := rfl

/-- Cyclic vertex list traversed by `M.facePerm` starting at dart `d`. -/
@[expose] noncomputable def faceCycle {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) :
    List V :=
  List.ofFn fun i : Fin (faceLen M d) ↦ ((M.facePerm ^ i.val) d).fst

/-- Counterclockwise outer face boundary corresponding to a clockwise outer-face dart `d_out`. -/
@[expose] noncomputable def outerCycle {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) :
    List V :=
  (faceCycle M d_out).reverse

/-- Explicit characterization of `outerCycle` as the reversal of `faceCycle`. -/
lemma outerCycle_eq_reverse {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) :
    outerCycle M d_out = (faceCycle M d_out).reverse := rfl

lemma facePerm_pow_fst_succ {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) (k : ℕ) :
    ((M.facePerm ^ (k + 1)) d).fst = ((M.facePerm ^ k) d).snd := by
  rw [pow_succ', Perm.mul_apply, M.facePerm_fst]

lemma mem_periodicPts_perm_of_finite {X : Type*} [Finite X] (σ : Perm X) (x : X) :
    x ∈ Function.periodicPts σ := by
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  change (σ ^ orderOf σ) x = x
  rw [pow_orderOf_eq_one, Perm.one_apply]

lemma sameCycle_iff_exists_nat_pow_of_finite {X : Type*} [Finite X] (σ : Perm X) (a b : X) :
    σ.SameCycle a b ↔ ∃ n : ℕ, (σ ^ n) a = b := by
  constructor
  · rintro ⟨k, rfl⟩
    let m : ℕ := orderOf σ
    have hm : 0 < m := orderOf_pos σ
    have hmod_nn : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (by exact_mod_cast hm.ne')
    refine ⟨(k % (m : ℤ)).toNat, ?_⟩
    have hpow : σ ^ (k % (m : ℤ)) = σ ^ k := by
      have hdiv : (m : ℤ) * (k / (m : ℤ)) + k % (m : ℤ) = k := Int.mul_ediv_add_emod k (m : ℤ)
      calc σ ^ (k % (m : ℤ))
          = (σ ^ (m : ℤ)) ^ (k / (m : ℤ)) * σ ^ (k % (m : ℤ)) := by
              rw [zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
        _ = σ ^ ((m : ℤ) * (k / (m : ℤ)) + k % (m : ℤ)) := by rw [← zpow_mul, ← zpow_add]
        _ = σ ^ k := by rw [hdiv]
    rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nn, hpow]
  · rintro ⟨n, rfl⟩
    exact ⟨(n : ℤ), by simp⟩

lemma faceLen_pos [Finite V] {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) :
    0 < faceLen M d := by
  have : Finite G.Dart := M.finite_dart
  exact Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm_of_finite M.facePerm d)

lemma facePerm_pow_faceLen {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) :
    (M.facePerm ^ faceLen M d) d = d := by
  change M.facePerm^[Function.minimalPeriod M.facePerm d] d = d
  exact Function.iterate_minimalPeriod

lemma facePerm_pow_mod_faceLen {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart)
    (k : ℕ) :
    (M.facePerm ^ (k % faceLen M d)) d = (M.facePerm ^ k) d := by
  change M.facePerm^[k % Function.minimalPeriod M.facePerm d] d = M.facePerm^[k] d
  exact Function.iterate_mod_minimalPeriod_eq

lemma facePerm_pow_injOn {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart)
    {i j : ℕ} (hi : i < faceLen M d) (hj : j < faceLen M d)
    (heq : (M.facePerm ^ i) d = (M.facePerm ^ j) d) : i = j := by
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hj hi heq.symm (Ne.symm hne) (by omega)
  have hper : Function.IsPeriodicPt M.facePerm (j - i) d := by
    change (M.facePerm ^ (j - i)) d = d
    have h1 : (M.facePerm ^ i) ((M.facePerm ^ (j - i)) d) = (M.facePerm ^ i) d := by
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), heq]
    exact (M.facePerm ^ i).injective h1
  have hle : faceLen M d ≤ j - i := hper.minimalPeriod_le (by omega)
  omega

lemma sameFace_iff_exists_pow_lt [Finite V] {G : SimpleGraph V} (M : PlanarMap G)
    {d₁ d₂ : G.Dart} :
    M.SameFace d₁ d₂ ↔ ∃ i < faceLen M d₁, (M.facePerm ^ i) d₁ = d₂ := by
  have : Finite G.Dart := M.finite_dart
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow_of_finite M.facePerm d₁ d₂).mp h
    refine ⟨k % faceLen M d₁, Nat.mod_lt _ (faceLen_pos M d₁), ?_⟩
    rw [facePerm_pow_mod_faceLen, hk]
  · rintro ⟨i, -, rfl⟩
    exact (sameCycle_iff_exists_nat_pow_of_finite M.facePerm d₁ _).mpr ⟨i, rfl⟩

lemma exists_rot_ne_self [Finite V] {G : SimpleGraph V} (h2 : G.IsVertexConnected 2)
    (M : PlanarMap G) (d : G.Dart) : M.rot d ≠ d := by
  intro hfix
  obtain ⟨u, hu_ne, hadj⟩ := h2.exists_adj_compl_of_two d.snd d.fst
  let d' : G.Dart := ⟨(d.fst, u), hadj⟩
  have hsc : M.rot.SameCycle d d' := M.sameCycle_of_fst_eq d d' rfl
  obtain ⟨k, hk⟩ := hsc
  have hinv : M.rot⁻¹ d = d := by
    change M.rot.symm d = d
    rw [M.rot.symm_apply_eq]; exact hfix.symm
  have hpow : ∀ n : ℤ, (M.rot ^ n) d = d := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, Perm.mul_apply, hfix, ih]
    | pred n ih => rw [sub_eq_add_neg, zpow_add, Perm.mul_apply, zpow_neg_one, hinv, ih]
  rw [hpow k] at hk
  exact hu_ne (congrArg (fun e : G.Dart ↦ e.snd) hk.symm)

/-- In a `2`-connected planar map, no edge has both sides on the same face. -/
theorem not_sameFace_symm [Finite V] {G : SimpleGraph V} (h2 : G.IsVertexConnected 2)
    (M : PlanarMap G) (d : G.Dart) : ¬ M.SameFace d d.symm := by
  intro h
  have h1 : M.SameFace d (M.facePerm d.symm) :=
    M.sameFace_trans h ⟨1, by simp⟩
  have hfst : d.fst = (M.facePerm d.symm).fst := by
    rw [M.facePerm_fst]; rfl
  have heq := M.eq_of_sameFace_of_fst_eq h2 h1 hfst
  rw [M.facePerm_apply, SimpleGraph.Dart.symm_symm] at heq
  exact exists_rot_ne_self h2 M d heq.symm

/-- Every face of a `2`-connected planar map has length at least `3`. -/
theorem three_le_faceLen [Finite V] {G : SimpleGraph V} (h2 : G.IsVertexConnected 2)
    (M : PlanarMap G) (d : G.Dart) : 3 ≤ faceLen M d := by
  have hpos := faceLen_pos M d
  by_contra hlt
  push Not at hlt
  have hcases : faceLen M d = 1 ∨ faceLen M d = 2 := by omega
  rcases hcases with h1 | h2len
  · have hfix := facePerm_pow_faceLen M d
    rw [h1, pow_one] at hfix
    have hfst := congrArg (fun e : G.Dart ↦ e.fst) hfix
    rw [M.facePerm_fst] at hfst
    exact d.adj.ne hfst.symm
  · have hfix := facePerm_pow_faceLen M d
    rw [h2len, pow_two, Perm.mul_apply] at hfix
    have hfst : (M.facePerm d).fst = d.snd := M.facePerm_fst d
    have hsnd : (M.facePerm d).snd = d.fst := by
      have h := congrArg (fun e : G.Dart ↦ e.fst) hfix
      rwa [M.facePerm_fst] at h
    have heq : M.facePerm d = d.symm := by
      ext
      · exact hfst
      · exact hsnd
    rw [M.facePerm_apply] at heq
    exact exists_rot_ne_self h2 M d.symm heq

lemma faceCycle_length {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) :
    (faceCycle M d).length = faceLen M d :=
  List.length_ofFn

lemma faceCycle_getElem {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart)
    (i : ℕ) (hi : i < (faceCycle M d).length) :
    (faceCycle M d)[i] = ((M.facePerm ^ i) d).fst := by
  simp [faceCycle]

/-- Every face cycle of a `2`-connected planar map is a simple cycle in `G`. -/
theorem isCycleList_faceCycle [Finite V] {G : SimpleGraph V} (h2 : G.IsVertexConnected 2)
    (M : PlanarMap G) (d : G.Dart) : G.IsCycleList (faceCycle M d) := by
  rw [isCycleList_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [faceCycle_length]; exact three_le_faceLen h2 M d
  · rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < faceLen M d := by simpa [faceCycle_length] using i.isLt
    have hj : j.val < faceLen M d := by simpa [faceCycle_length] using j.isLt
    simp only [faceCycle_getElem] at hij
    have hsf : M.SameFace ((M.facePerm ^ i.val) d) ((M.facePerm ^ j.val) d) :=
      M.sameFace_trans
        (M.sameFace_symm (⟨(i.val : ℤ), by simp⟩ : M.SameFace d ((M.facePerm ^ i.val) d)))
        (⟨(j.val : ℤ), by simp⟩ : M.SameFace d ((M.facePerm ^ j.val) d))
    have hdeq := M.eq_of_sameFace_of_fst_eq h2 hsf hij
    exact Fin.ext (facePerm_pow_injOn M d hi hj hdeq)
  · intro i
    have hi : i.val < faceLen M d := by simpa [faceCycle_length] using i.isLt
    simp only [faceCycle_getElem, faceCycle_length]
    rw [facePerm_pow_mod_faceLen, facePerm_pow_fst_succ]
    exact ((M.facePerm ^ i.val) d).adj

lemma mem_faceCycle_iff [Finite V] {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) (v : V) :
    v ∈ faceCycle M d ↔ ∃ e : G.Dart, M.SameFace e d ∧ e.fst = v := by
  simp only [faceCycle, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(M.facePerm ^ i.val) d, M.sameFace_symm ⟨(i.val : ℤ), by simp⟩, rfl⟩
  · rintro ⟨e, hsf, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (sameFace_iff_exists_pow_lt M).mp (M.sameFace_symm hsf)
    exact ⟨⟨i, hi⟩, rfl⟩

/-- Directed edges along `faceCycle M d` are precisely the darts in `d`'s face orbit. -/
theorem hasDirEdge_faceCycle_iff [Finite V] {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart)
    (u v : V) :
    hasDirEdge (faceCycle M d) u v ↔
      ∃ e : G.Dart, M.SameFace e d ∧ e.fst = u ∧ e.snd = v := by
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    have hi' : i < faceLen M d := by simpa [faceCycle_length] using hi
    simp only [faceCycle_getElem, faceCycle_length] at h1 h2
    rw [facePerm_pow_mod_faceLen, facePerm_pow_fst_succ] at h2
    exact ⟨(M.facePerm ^ i) d, M.sameFace_symm ⟨(i : ℤ), by simp⟩, h1, h2⟩
  · rintro ⟨e, hsf, hu, hv⟩
    obtain ⟨i, hi, rfl⟩ := (sameFace_iff_exists_pow_lt M).mp (M.sameFace_symm hsf)
    refine ⟨i, by simpa [faceCycle_length] using hi, ?_, ?_⟩
    · simpa [faceCycle_getElem] using hu
    · simp only [faceCycle_getElem, faceCycle_length]
      rw [facePerm_pow_mod_faceLen, facePerm_pow_fst_succ]
      exact hv

/-- Clean equivalence: reversing a cycle list reverses all directed edges. -/
theorem hasDirEdge_reverse_iff {L : List V} (hL : 1 ≤ L.length) (u v : V) :
    hasDirEdge L.reverse u v ↔ hasDirEdge L v u := by
  have hlen : L.reverse.length = L.length := List.length_reverse
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    have hi' : i < L.length := hlen ▸ hi
    simp only [List.getElem_reverse, hlen] at h1 h2
    by_cases hlast : i + 1 = L.length
    · refine ⟨L.length - 1, by omega, ?_, ?_⟩
      · have : L.length - 1 - (i + 1) % L.length = L.length - 1 := by
          rw [hlast, Nat.mod_self, Nat.sub_zero]
        simpa [this] using h2
      · have hmod : (L.length - 1 + 1) % L.length = 0 := by
          rw [Nat.sub_add_cancel hL, Nat.mod_self]
        have h0 : L.length - 1 - i = 0 := by omega
        simpa [hmod, h0] using h1
    · have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨L.length - 1 - (i + 1), by omega, ?_, ?_⟩
      · simpa [hmod] using h2
      · have hnext : (L.length - 1 - (i + 1) + 1) % L.length = L.length - 1 - i := by
          rw [show L.length - 1 - (i + 1) + 1 = L.length - 1 - i by omega]
          exact Nat.mod_eq_of_lt (by omega)
        simpa [hnext] using h1
  · rintro ⟨j, hj, h1, h2⟩
    by_cases hlast : j + 1 = L.length
    · refine ⟨L.length - 1, by omega, ?_, ?_⟩
      · simp only [List.getElem_reverse]
        convert h2 using 2; rw [hlast, Nat.mod_self]; omega
      · simp only [List.getElem_reverse, List.length_reverse]
        convert h1 using 2
        rw [Nat.sub_add_cancel hL, Nat.mod_self]; omega
    · refine ⟨L.length - 1 - (j + 1), by omega, ?_, ?_⟩
      · simp only [List.getElem_reverse]
        convert h2 using 2
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp only [List.getElem_reverse, List.length_reverse]
        convert h1 using 2
        rw [show L.length - 1 - (j + 1) + 1 = L.length - 1 - j by omega,
          Nat.mod_eq_of_lt (by omega)]
        omega

/-- The outer boundary `outerCycle M d_out` is a simple cycle in `G`. -/
theorem isCycleList_outerCycle [Finite V] {G : SimpleGraph V} (h2 : G.IsVertexConnected 2)
    (M : PlanarMap G) (d_out : G.Dart) : G.IsCycleList (outerCycle M d_out) := by
  have hcyc := isCycleList_faceCycle h2 M d_out
  rw [isCycleList_iff] at hcyc ⊢
  refine ⟨by simpa [outerCycle] using hcyc.1, by simpa [outerCycle] using hcyc.2.1, fun i ↦ ?_⟩
  have hlen : 1 ≤ (faceCycle M d_out).length := by omega
  have hdir : hasDirEdge (outerCycle M d_out) ((outerCycle M d_out)[i.val])
      ((outerCycle M d_out)[(i.val + 1) % (outerCycle M d_out).length]'(Nat.mod_lt _
        (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))) :=
    ⟨i.val, i.isLt, rfl, rfl⟩
  have hrev := (hasDirEdge_reverse_iff hlen _ _).mp hdir
  exact (SimpleGraph.IsCycleList.adj_of_hasDirEdge (isCycleList_faceCycle h2 M d_out) hrev).symm

/-- Directed edges of `outerCycle M d_out` are the reverses of the darts in `d_out`'s face. -/
theorem hasDirEdge_outerCycle_iff [Finite V] {G : SimpleGraph V} (h2 : G.IsVertexConnected 2)
    (M : PlanarMap G) (d_out : G.Dart) (u v : V) :
    hasDirEdge (outerCycle M d_out) u v ↔
      ∃ e : G.Dart, M.SameFace e.symm d_out ∧ e.fst = u ∧ e.snd = v := by
  have hlen : 1 ≤ (faceCycle M d_out).length := by
    rw [faceCycle_length]; have := three_le_faceLen h2 M d_out; omega
  rw [outerCycle, hasDirEdge_reverse_iff hlen, hasDirEdge_faceCycle_iff]
  constructor
  · rintro ⟨e, hsf, hv, hu⟩
    exact ⟨e.symm, by simpa using hsf, hu, hv⟩
  · rintro ⟨e, hsf, hu, hv⟩
    exact ⟨e.symm, hsf, hv, hu⟩

lemma mem_outerCycle_iff [Finite V] {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart)
    (v : V) : v ∈ outerCycle M d_out ↔ ∃ e : G.Dart, M.SameFace e d_out ∧ e.fst = v := by
  rw [outerCycle, List.mem_reverse, mem_faceCycle_iff]

/-- Canonical finite set of counterclockwise interior face cycles of a planar map `M` with
respect to outer-face dart `d_out`. -/
@[expose] noncomputable def interiorFaces [Fintype V] {G : SimpleGraph V}
    (M : PlanarMap G) (d_out : G.Dart) : Finset (List V) := by
  classical
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  let Q := Quotient (SameCycle.setoid M.facePerm)
  let _ : Fintype Q := Quotient.fintype (SameCycle.setoid M.facePerm)
  exact (Finset.univ.erase (Quotient.mk (SameCycle.setoid M.facePerm) d_out)).image
    (fun q : Q ↦ faceCycle M q.out)

lemma mem_interiorFaces_iff [Fintype V] {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart)
    (F : List V) :
    F ∈ interiorFaces M d_out ↔
      ∃ q : Quotient (SameCycle.setoid M.facePerm),
        q ≠ Quotient.mk (SameCycle.setoid M.facePerm) d_out ∧ faceCycle M q.out = F := by
  classical
  simp [interiorFaces]

lemma faceCycle_eq_of_mem_interiorFaces [Fintype V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart) {F : List V}
    (hF : F ∈ interiorFaces M d_out) : G.IsCycleList F := by
  rcases (mem_interiorFaces_iff M d_out F).mp hF with ⟨q, -, rfl⟩
  exact isCycleList_faceCycle h2 M q.out

lemma sameFace_out_of_mem_interiorFaces [Fintype V] {G : SimpleGraph V}
    (M : PlanarMap G) (d_out : G.Dart) (d : G.Dart) (hnot : ¬ M.SameFace d d_out) :
    let q : Quotient (SameCycle.setoid M.facePerm) := Quotient.mk _ d
    faceCycle M q.out ∈ interiorFaces M d_out ∧ M.SameFace q.out d := by
  classical
  intro q
  refine ⟨(mem_interiorFaces_iff M d_out _).mpr ⟨q, fun heq ↦ hnot (Quotient.exact heq), rfl⟩, ?_⟩
  exact Quotient.exact (Quotient.out_eq q)

lemma interiorFaces_unique_of_hasDirEdge [Fintype V] {G : SimpleGraph V}
    (M : PlanarMap G) (d_out : G.Dart) {F₁ F₂ : List V}
    (hF₁ : F₁ ∈ interiorFaces M d_out) (hF₂ : F₂ ∈ interiorFaces M d_out)
    {u v : V} (h1 : hasDirEdge F₁ u v) (h2 : hasDirEdge F₂ u v) : F₁ = F₂ := by
  rcases (mem_interiorFaces_iff M d_out F₁).mp hF₁ with ⟨q₁, -, rfl⟩
  rcases (mem_interiorFaces_iff M d_out F₂).mp hF₂ with ⟨q₂, -, rfl⟩
  obtain ⟨e₁, hsf₁, hu₁, hv₁⟩ := (hasDirEdge_faceCycle_iff M q₁.out u v).mp h1
  obtain ⟨e₂, hsf₂, hu₂, hv₂⟩ := (hasDirEdge_faceCycle_iff M q₂.out u v).mp h2
  have heq : e₁ = e₂ := by
    ext
    · exact hu₁.trans hu₂.symm
    · exact hv₁.trans hv₂.symm
  subst heq
  have hsfq : M.SameFace q₁.out q₂.out := M.sameFace_trans (M.sameFace_symm hsf₁) hsf₂
  have hqq : q₁ = q₂ := by
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
    exact Quotient.sound hsfq
  rw [hqq]

/-- Outer-edge incidence condition for `(outerCycle M d_out, interiorFaces M d_out)`. -/
theorem interiorFaces_inc_outer [Fintype V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart)
    (u v : V) (hdir : hasDirEdge (outerCycle M d_out) u v) :
    (∃! F, F ∈ interiorFaces M d_out ∧ hasDirEdge F u v) ∧
      (∀ F ∈ interiorFaces M d_out, ¬ hasDirEdge F v u) := by
  obtain ⟨e, hsf_symm, hu, hv⟩ := (hasDirEdge_outerCycle_iff h2 M d_out u v).mp hdir
  have hnot_out : ¬ M.SameFace e d_out := fun hsf ↦
    not_sameFace_symm h2 M e (M.sameFace_trans hsf (M.sameFace_symm hsf_symm))
  constructor
  · obtain ⟨hmem, hsf_q⟩ := sameFace_out_of_mem_interiorFaces M d_out e hnot_out
    refine ⟨_, ⟨hmem, (hasDirEdge_faceCycle_iff M _ u v).mpr ⟨e, M.sameFace_symm hsf_q, hu, hv⟩⟩,
      fun F' ⟨hF'm, hF'd⟩ ↦ interiorFaces_unique_of_hasDirEdge M d_out hF'm hmem hF'd
        ((hasDirEdge_faceCycle_iff M _ u v).mpr ⟨e, M.sameFace_symm hsf_q, hu, hv⟩)⟩
  · intro F hFm hFvu
    rcases (mem_interiorFaces_iff M d_out F).mp hFm with ⟨q, hqne, rfl⟩
    obtain ⟨e', hsf', hv', hu'⟩ := (hasDirEdge_faceCycle_iff M q.out v u).mp hFvu
    have heq : e' = e.symm := by
      ext
      · exact hv'.trans hv.symm
      · exact hu'.trans hu.symm
    subst heq
    have hqout : M.SameFace q.out d_out := M.sameFace_trans (M.sameFace_symm hsf') hsf_symm
    exact hqne ((Quotient.out_eq q).symm.trans (Quotient.sound hqout))

/-- Interior-edge incidence condition for `(outerCycle M d_out, interiorFaces M d_out)`. -/
theorem interiorFaces_inc_inner [Fintype V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart)
    (u v : V) (huv : G.Adj u v)
    (hno1 : ¬ hasDirEdge (outerCycle M d_out) u v)
    (hno2 : ¬ hasDirEdge (outerCycle M d_out) v u) :
    (∃! F, F ∈ interiorFaces M d_out ∧ hasDirEdge F u v) ∧
      (∃! F, F ∈ interiorFaces M d_out ∧ hasDirEdge F v u) := by
  let e : G.Dart := ⟨(u, v), huv⟩
  have hne1 : ¬ M.SameFace e d_out := fun hsf ↦
    hno2 ((hasDirEdge_outerCycle_iff h2 M d_out v u).mpr ⟨e.symm, by simpa using hsf, rfl, rfl⟩)
  have hne2 : ¬ M.SameFace e.symm d_out := fun hsf ↦
    hno1 ((hasDirEdge_outerCycle_iff h2 M d_out u v).mpr ⟨e, hsf, rfl, rfl⟩)
  constructor
  · obtain ⟨hmem, hsf_q⟩ := sameFace_out_of_mem_interiorFaces M d_out e hne1
    have hdir : hasDirEdge _ u v :=
      (hasDirEdge_faceCycle_iff M _ u v).mpr ⟨e, M.sameFace_symm hsf_q, rfl, rfl⟩
    exact ⟨_, ⟨hmem, hdir⟩, fun F' ⟨hF'm, hF'd⟩ ↦
      interiorFaces_unique_of_hasDirEdge M d_out hF'm hmem hF'd hdir⟩
  · obtain ⟨hmem, hsf_q⟩ := sameFace_out_of_mem_interiorFaces M d_out e.symm hne2
    have hdir : hasDirEdge _ v u :=
      (hasDirEdge_faceCycle_iff M _ v u).mpr ⟨e.symm, M.sameFace_symm hsf_q, rfl, rfl⟩
    exact ⟨_, ⟨hmem, hdir⟩, fun F' ⟨hF'm, hF'd⟩ ↦
      interiorFaces_unique_of_hasDirEdge M d_out hF'm hmem hF'd hdir⟩

end PlanarMapFaces

section EulerSignChanges

variable {V : Type*}

/-! ### 5. Euler Sign-Change Counting Theorem -/

/-- Number of sign changes around vertex `v` in `M.rot` for a height function `x : V → ℝ`. -/
@[expose] noncomputable def vertexSignChanges [Fintype V] {H : SimpleGraph V}
    (M : PlanarMap H) (x : V → ℝ) (v : V) : ℕ := by
  classical
  let _ : Fintype H.Dart := Fintype.ofFinite H.Dart
  exact (Finset.univ.filter fun d : H.Dart ↦
    d.fst = v ∧ (decide (x d.fst < x d.snd) ≠ decide (x (M.rot d).fst < x (M.rot d).snd))).card

/-- Number of local extrema along the face orbit of dart `d₀` in `M.facePerm` for `x : V → ℝ`. -/
@[expose] noncomputable def faceExtrema [Fintype V] {H : SimpleGraph V}
    (M : PlanarMap H) (x : V → ℝ) (d₀ : H.Dart) : ℕ := by
  classical
  let _ : Fintype H.Dart := Fintype.ofFinite H.Dart
  exact (Finset.univ.filter fun d : H.Dart ↦
    M.SameFace d d₀ ∧
      (decide (x d.fst < x d.snd) ≠
        decide (x (M.facePerm d).fst < x (M.facePerm d).snd))).card

/-- Any finset `S` of darts on the same face as `d₀` whose members are all local extrema for `x`
has cardinality at most `faceExtrema M x d₀`. -/
lemma card_le_faceExtrema [Fintype V] {H : SimpleGraph V} (M : PlanarMap H)
    (x : V → ℝ) (d₀ : H.Dart) (S : Finset H.Dart)
    (hS : ∀ d ∈ S, M.SameFace d d₀ ∧
      ¬ (x d.fst < x d.snd ↔ x (M.facePerm d).fst < x (M.facePerm d).snd)) :
    S.card ≤ faceExtrema M x d₀ := by
  classical
  unfold faceExtrema
  refine Finset.card_le_card fun d hd ↦ ?_
  obtain ⟨hsf, hne⟩ := hS d hd
  refine Finset.mem_filter.mpr ⟨@Finset.mem_univ _ (Fintype.ofFinite H.Dart) d, hsf, ?_⟩
  simpa only [ne_eq, decide_eq_decide] using hne

/-- Any two darts on the same face have the same `faceExtrema` count. -/
lemma faceExtrema_of_sameFace [Fintype V] {H : SimpleGraph V} (M : PlanarMap H)
    (x : V → ℝ) {d₁ d₀ : H.Dart} (hsf : M.SameFace d₁ d₀) :
    faceExtrema M x d₁ = faceExtrema M x d₀ := by
  classical
  unfold faceExtrema
  dsimp only
  congr 1; ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_left fun _ ↦ ⟨fun h ↦ M.sameFace_trans h hsf,
    fun h ↦ M.sameFace_trans h (M.sameFace_symm hsf)⟩

/-- Helper: on any finite cycle of a permutation `σ`, a non-constant `Bool` function has at least
`2` transitions `f (σ a) ≠ f a`. -/
lemma two_le_cycle_transitions {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Perm X) (f : X → Bool) {a b : X} (hsc : σ.SameCycle a b) (hne : f a ≠ f b) :
    2 ≤ (Finset.univ.filter fun z : X ↦ σ.SameCycle z a ∧ f (σ z) ≠ f z).card := by
  classical
  -- Find a transition from f a to !f a along the forward orbit from a to b, and another back
  -- from f b to f a along the forward orbit from b to a.
  have hfind : ∀ u w : X, σ.SameCycle u w → f u ≠ f w →
      ∃ z : X, σ.SameCycle z u ∧ f z = f u ∧ f (σ z) ≠ f u := by
    intro u w hsc' hne'
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow_of_finite σ u w).mp hsc'
    have hex : ∃ n : ℕ, f ((σ ^ n) u) ≠ f u := ⟨k, by rw [hk]; exact hne'.symm⟩
    let n₀ := Nat.find hex
    have hn₀_spec : f ((σ ^ n₀) u) ≠ f u := Nat.find_spec hex
    have hn₀_pos : 0 < n₀ := by
      by_contra h0; have : n₀ = 0 := by omega
      simp [this] at hn₀_spec
    have hprev : f ((σ ^ (n₀ - 1)) u) = f u := by
      by_contra hne_p
      exact Nat.find_min hex (by omega : n₀ - 1 < n₀) hne_p
    refine ⟨(σ ^ (n₀ - 1)) u,
      ((sameCycle_iff_exists_nat_pow_of_finite σ u _).mpr ⟨n₀ - 1, rfl⟩).symm, hprev, ?_⟩
    have hstep : σ ((σ ^ (n₀ - 1)) u) = (σ ^ n₀) u := by
      rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hn₀_pos]
    rwa [hstep]
  obtain ⟨z₁, hz₁_sc, hz₁_eq, hz₁_ne⟩ := hfind a b hsc hne
  obtain ⟨z₂, hz₂_sc, hz₂_eq, hz₂_ne⟩ := hfind b a hsc.symm hne.symm
  have hz₁_mem : z₁ ∈ Finset.univ.filter fun z : X ↦ σ.SameCycle z a ∧ f (σ z) ≠ f z :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₁_sc, by rw [hz₁_eq]; exact hz₁_ne⟩
  have hz₂_mem : z₂ ∈ Finset.univ.filter fun z : X ↦ σ.SameCycle z a ∧ f (σ z) ≠ f z :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₂_sc.trans hsc.symm, by rw [hz₂_eq]; exact hz₂_ne⟩
  have hz12 : z₁ ≠ z₂ := fun h ↦ hne (hz₁_eq.symm.trans (congrArg f h |>.trans hz₂_eq))
  have hsub : ({z₁, z₂} : Finset X) ⊆
      Finset.univ.filter fun z : X ↦ σ.SameCycle z a ∧ f (σ z) ≠ f z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hz₁_mem
    · rw [Finset.mem_singleton.mp hz']; exact hz₂_mem
  calc 2 = ({z₁, z₂} : Finset X).card := (Finset.card_pair hz12).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- **Euler Sign-Change Theorem**: for any injective `x : V → ℝ` on a `2`-connected planar map `M`
where every vertex outside `{v_min, v_max}` has both a higher and a lower neighbor, every vertex
outside `{v_min, v_max}` has exactly `2` sign changes, `v_min` and `v_max` have `0`, and every
face of `M` has exactly `2` local extrema. -/
theorem euler_sign_change_eq [Fintype V] {H : SimpleGraph V}
    (h2 : H.IsVertexConnected 2) (M : PlanarMap H)
    {x : V → ℝ} (hx_inj : Function.Injective x)
    {v_min v_max : V} (hmin_ne_max : v_min ≠ v_max)
    (hnonext : ∀ v : V, v ≠ v_min → v ≠ v_max →
      (∃ u₁ : V, H.Adj v u₁ ∧ x v < x u₁) ∧ (∃ u₂ : V, H.Adj v u₂ ∧ x u₂ < x v)) :
    (∀ v : V, v ≠ v_min → v ≠ v_max → vertexSignChanges M x v = 2) ∧
    vertexSignChanges M x v_min = 0 ∧
    vertexSignChanges M x v_max = 0 ∧
    (∀ d₀ : H.Dart, faceExtrema M x d₀ = 2) := by
  classical
  let _ : Fintype H.Dart := Fintype.ofFinite H.Dart
  let isUp : H.Dart → Bool := fun d ↦ decide (x d.fst < x d.snd)
  have hisUp_symm : ∀ d : H.Dart, isUp d.symm = !isUp d := by
    intro d
    change decide (x d.snd < x d.fst) = !decide (x d.fst < x d.snd)
    rcases lt_or_gt_of_ne (hx_inj.ne d.adj.ne) with hlt | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [hgt, not_lt_of_gt hgt]
  let ScSet : Finset H.Dart := Finset.univ.filter fun d : H.Dart ↦ isUp d ≠ isUp (M.rot d)
  let ExtSet : Finset H.Dart := Finset.univ.filter fun d : H.Dart ↦ isUp d ≠ isUp (M.facePerm d)
  have hsum_card : ScSet.card + ExtSet.card = Fintype.card H.Dart := by
    have hsc_eq : ScSet.card =
        (Finset.univ.filter fun d : H.Dart ↦ isUp d = isUp (M.facePerm d)).card := by
      refine Finset.card_bij (fun d _ ↦ d.symm) ?_ ?_ ?_
      · intro d hd
        simp only [ScSet, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        rw [M.facePerm_apply, SimpleGraph.Dart.symm_symm, hisUp_symm]
        cases h1 : isUp d <;> cases h2 : isUp (M.rot d) <;> simp_all
      · intro a _ b _ hab
        simpa only [SimpleGraph.Dart.symm_symm] using congrArg SimpleGraph.Dart.symm hab
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        refine ⟨d.symm, ?_, SimpleGraph.Dart.symm_symm d⟩
        simp only [ScSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hisUp_symm, ← M.facePerm_apply]
        cases h1 : isUp d <;> cases h2 : isUp (M.facePerm d) <;> simp_all
    rw [hsc_eq, ← Finset.card_union_of_disjoint]
    · convert Finset.card_univ (α := H.Dart)
      ext d
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ExtSet]
      exact ⟨fun _ ↦ trivial, fun _ ↦ eq_or_ne (isUp d) (isUp (M.facePerm d))⟩
    · rw [Finset.disjoint_filter]
      intro d _ h1 h2; exact h2 h1
  have hSc_sum : ∑ v : V, vertexSignChanges M x v = ScSet.card := by
    simp only [vertexSignChanges]
    rw [← Finset.card_biUnion]
    · congr 1; ext d
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, ScSet, isUp]
      exact ⟨fun ⟨v, _, hne⟩ ↦ hne, fun hne ↦ ⟨d.fst, rfl, hne⟩⟩
    · intro u _ v _ huv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro d hu hv
      exact huv ((Finset.mem_filter.mp hu).2.1.symm.trans (Finset.mem_filter.mp hv).2.1)
  let Q := Quotient (SameCycle.setoid M.facePerm)
  let _ : Fintype Q := Quotient.fintype (SameCycle.setoid M.facePerm)
  have hExt_sum : ∑ q : Q, faceExtrema M x q.out = ExtSet.card := by
    simp only [faceExtrema]
    rw [← Finset.card_biUnion]
    · congr 1; ext d
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, ExtSet, isUp]
      constructor
      · rintro ⟨q, -, hne⟩; exact hne
      · intro hne
        let q : Q := Quotient.mk _ d
        exact ⟨q, Quotient.exact (Quotient.out_eq q).symm, hne⟩
    · intro q₁ _ q₂ _ hq
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro d h1 h2
      have hsf1 : M.SameFace d q₁.out := (Finset.mem_filter.mp h1).2.1
      have hsf2 : M.SameFace d q₂.out := (Finset.mem_filter.mp h2).2.1
      have heq : q₁ = q₂ := by
        rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
        exact Quotient.sound (M.sameFace_trans (M.sameFace_symm hsf1) hsf2)
      exact hq heq
  have hsc_ge : ∀ v : V, v ≠ v_min → v ≠ v_max → 2 ≤ vertexSignChanges M x v := by
    intro v hv1 hv2
    obtain ⟨⟨u₁, hvu₁, hgt⟩, ⟨u₂, hvu₂, hlt⟩⟩ := hnonext v hv1 hv2
    let d₁ : H.Dart := ⟨(v, u₁), hvu₁⟩
    let d₂ : H.Dart := ⟨(v, u₂), hvu₂⟩
    have hsc : M.rot.SameCycle d₁ d₂ := M.sameCycle_of_fst_eq d₁ d₂ rfl
    have hne : isUp d₁ ≠ isUp d₂ := by
      simp [isUp, d₁, d₂, hgt, not_lt_of_gt hlt]
    have h2' := two_le_cycle_transitions M.rot isUp hsc hne
    refine h2'.trans (Finset.card_le_card fun d hd ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    have hfst : d.fst = v := by
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow_of_finite M.rot d d₁).mp hd.1
      have hpow : ∀ n : ℕ, ∀ e : H.Dart, ((M.rot ^ n) e).fst = e.fst := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ih => intro e; rw [pow_succ', Perm.mul_apply, M.rot_fst, ih]
      rw [← hpow k d, hk]
    exact ⟨hfst, hd.2.symm⟩
  -- Lower bound: faceExtrema M x d₀ ≥ 2 for every dart d₀!
  have hext_ge : ∀ d₀ : H.Dart, 2 ≤ faceExtrema M x d₀ := by
    intro d₀
    let orb : Finset H.Dart := Finset.univ.filter fun d : H.Dart ↦ M.SameFace d d₀
    have horb_ne : orb.Nonempty :=
      ⟨d₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.sameFace_refl d₀⟩⟩
    obtain ⟨d_max, hd_max_mem, hd_max⟩ := Finset.exists_max_image orb (fun d ↦ x d.fst) horb_ne
    obtain ⟨d_min, hd_min_mem, hd_min⟩ := Finset.exists_min_image orb (fun d ↦ x d.fst) horb_ne
    have hmax_sf : M.SameFace d_max d₀ := (Finset.mem_filter.mp hd_max_mem).2
    have hmin_sf : M.SameFace d_min d₀ := (Finset.mem_filter.mp hd_min_mem).2
    have hnext_max_sf : M.SameFace (M.facePerm d_max) d₀ :=
      M.sameFace_trans (M.sameFace_symm ⟨1, by simp⟩) hmax_sf
    have hnext_min_sf : M.SameFace (M.facePerm d_min) d₀ :=
      M.sameFace_trans (M.sameFace_symm ⟨1, by simp⟩) hmin_sf
    have hle_max : x d_max.snd ≤ x d_max.fst := by
      rw [← M.facePerm_fst]
      exact hd_max (M.facePerm d_max) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnext_max_sf⟩)
    have hge_min : x d_min.fst ≤ x d_min.snd := by
      rw [← M.facePerm_fst]
      exact hd_min (M.facePerm d_min) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnext_min_sf⟩)
    have hlt_max : x d_max.snd < x d_max.fst :=
      lt_of_le_of_ne hle_max (hx_inj.ne d_max.adj.ne.symm)
    have hlt_min : x d_min.fst < x d_min.snd :=
      lt_of_le_of_ne hge_min (hx_inj.ne d_min.adj.ne)
    have hne : isUp d_min ≠ isUp d_max := by
      simp [isUp, hlt_min, not_lt_of_gt hlt_max]
    have h2' := two_le_cycle_transitions M.facePerm isUp
      (M.sameFace_trans hmin_sf (M.sameFace_symm hmax_sf)) hne
    refine h2'.trans (Finset.card_le_card fun d hd ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact ⟨M.sameFace_trans hd.1 hmin_sf, hd.2.symm⟩
  -- Euler's formula: Fintype.card H.Dart + 4 = 2 * Fintype.card V + 2 * Fintype.card Q.
  have heuler : Fintype.card H.Dart + 4 = 2 * Fintype.card V + 2 * Fintype.card Q := by
    have hnoiso : ∀ v : V, ∃ w : V, H.Adj v w := fun v ↦ by
      obtain ⟨u, -, hadj⟩ := h2.exists_adj_compl_of_two v v; exact ⟨u, hadj⟩
    have hrot_card : TauCeti.orbitCount M.rot = Fintype.card V := M.orbitCount_rot_eq_card hnoiso
    have hface_card : TauCeti.orbitCount M.facePerm = Fintype.card Q := by
      rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    have hchar := M.dartEulerChar_eq_two
    rw [dartEulerChar_eq_mul_right, ← M.facePerm_def, hrot_card, hface_card] at hchar
    have hedge := TauCeti.two_mul_involutionEdgeCount_of_isPerfectMatching
      (isPerfectMatching_dartSymmPerm H)
    omega
  -- Sum inequalities force exact equality everywhere!
  let Vmid : Finset V := (Finset.univ.erase v_min).erase v_max
  have hVmid_card : Vmid.card + 2 = Fintype.card V := by
    have h1 : v_max ∈ Finset.univ.erase v_min :=
      Finset.mem_erase.mpr ⟨hmin_ne_max.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have h2card : 3 ≤ Fintype.card V := (isVertexConnected_two_iff_card H).mp h2 |>.1
    omega
  have hSc_split : ScSet.card =
      vertexSignChanges M x v_min + vertexSignChanges M x v_max +
        ∑ v ∈ Vmid, vertexSignChanges M x v := by
    rw [← hSc_sum]
    have h1 : v_max ∈ Finset.univ.erase v_min :=
      Finset.mem_erase.mpr ⟨hmin_ne_max.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v_min),
      ← Finset.add_sum_erase _ _ h1, add_assoc]
  have hVmid_ge : 2 * Vmid.card ≤ ∑ v ∈ Vmid, vertexSignChanges M x v := by
    calc 2 * Vmid.card = ∑ _ ∈ Vmid, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ Vmid, vertexSignChanges M x v := Finset.sum_le_sum fun v hv ↦ by
        have h := Finset.mem_erase.mp hv
        have h' := Finset.mem_erase.mp h.2
        exact hsc_ge v h'.1 h.1
  have hQ_ge : 2 * Fintype.card Q ≤ ExtSet.card := by
    rw [← hExt_sum]
    calc 2 * Fintype.card Q = ∑ _ : Q, 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ q : Q, faceExtrema M x q.out := Finset.sum_le_sum fun q _ ↦ hext_ge q.out
  have hVmid_eq : ∑ v ∈ Vmid, vertexSignChanges M x v = 2 * Vmid.card := by omega
  have hQ_eq : ∑ q : Q, faceExtrema M x q.out = 2 * Fintype.card Q := by omega
  have hmin0 : vertexSignChanges M x v_min = 0 := by omega
  have hmax0 : vertexSignChanges M x v_max = 0 := by omega
  refine ⟨fun v hv1 hv2 ↦ ?_, hmin0, hmax0, fun d₀ ↦ ?_⟩
  · have hv_mem : v ∈ Vmid :=
      Finset.mem_erase.mpr ⟨hv2, Finset.mem_erase.mpr ⟨hv1, Finset.mem_univ _⟩⟩
    have hsub0 : ∑ u ∈ Vmid, (vertexSignChanges M x u - 2) = 0 := by
      have hle : ∀ u ∈ Vmid, 2 ≤ vertexSignChanges M x u := fun u hu ↦ by
        have h := Finset.mem_erase.mp hu; have h' := Finset.mem_erase.mp h.2
        exact hsc_ge u h'.1 h.1
      have hadd : (∑ u ∈ Vmid, (vertexSignChanges M x u - 2)) + ∑ _ ∈ Vmid, 2 =
          ∑ u ∈ Vmid, vertexSignChanges M x u := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u hu ↦ Nat.sub_add_cancel (hle u hu)
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at hadd; omega
    have h0 := (Finset.sum_eq_zero_iff.mp hsub0) v hv_mem
    have hge := hsc_ge v hv1 hv2
    omega
  · let q₀ : Q := Quotient.mk _ d₀
    have hsub0 : ∑ q : Q, (faceExtrema M x q.out - 2) = 0 := by
      have hadd : (∑ q : Q, (faceExtrema M x q.out - 2)) + ∑ _ : Q, 2 =
          ∑ q : Q, faceExtrema M x q.out := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ Nat.sub_add_cancel (hext_ge q.out)
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hadd; omega
    have h0 := (Finset.sum_eq_zero_iff.mp hsub0) q₀ (Finset.mem_univ _)
    have hge := hext_ge q₀.out
    have hsame : faceExtrema M x d₀ = faceExtrema M x q₀.out := by
      have hsf : M.SameFace q₀.out d₀ := Quotient.exact (Quotient.out_eq q₀)
      simp only [faceExtrema]
      congr 1; ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_left fun _ ↦ ⟨fun h ↦ M.sameFace_trans h (M.sameFace_symm hsf),
        fun h ↦ M.sameFace_trans h hsf⟩
    omega


end EulerSignChanges

end Papers.arxiv_2410_12083
