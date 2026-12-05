module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Hamann, Karl Heuer, "An End Degree
   for Digraphs", arXiv:2412.01514, https://arxiv.org/abs/2412.01514, DOI:
   https://doi.org/10.1002/jgt.70084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Ends

/-!
# End Degree of Digraphs (`\label{sec:deg}`)

Formalization of Section 3 (`\label{sec:deg}`, Theorem `\label{thm:endDeg}` and the attainment of
the supremum in end in-degree and out-degree) of Matthias Hamann and Karl Heuer,
*"An end degree for digraphs"* (`arXiv:2412.01514v2`).

## Main declarations

- `Papers.«arxiv-2412.01514».endDeg_rays` and `Papers.«arxiv-2412.01514».endDeg_rays_countable`:
  Theorem `\label{thm:endDeg}` part `(i)` — if an end `ω` of a digraph `D` contains `n` pairwise
  vertex-disjoint rays for every `n : ℕ`, then `ω` contains infinitely many (in fact, countably
  infinitely many) pairwise vertex-disjoint rays.
- `Papers.«arxiv-2412.01514».endDeg_antiRays` and
  `Papers.«arxiv-2412.01514».endDeg_antiRays_countable`:
  Theorem `\label{thm:endDeg}` part `(ii)` — the dual statement for anti-rays, deduced via arc
  reversal (`Digraph.End.reverseOrderIso`).
- `Papers.«arxiv-2412.01514».inDegree_attained`, `Papers.«arxiv-2412.01514».inDegree_eq_top_iff`,
  `Papers.«arxiv-2412.01514».outDegree_attained`, and
  `Papers.«arxiv-2412.01514».outDegree_eq_top_iff`:
  Attainment of the supremum in `Digraph.End.inDegree` and `Digraph.End.outDegree`.
- Definitional unfolding helpers for downstream modules: `subgraph_rayInit_eq`,
  `subgraph_segment_eq`, `paramDipath_startVertex_eq`, `paramDipath_endVertex_eq`, `end_rays_eq`,
  `end_antiRays_eq`, and `end_inDegree_eq`.

## Source correspondence

- `End-degree_arx_v2.tex`, Section 3 (`\label{sec:deg}`,
  lines 298–353):
  - `\label{thm:endDeg}` `\ref{itm:endDeg1}`: `endDeg_rays`, `endDeg_rays_countable`.
  - `\label{thm:endDeg}` `\ref{itm:endDeg2}`: `endDeg_antiRays`, `endDeg_antiRays_countable`.
  - Lines 351–352 (`d^-(ω)` and `d^+(ω)`): `inDegree_attained`, `inDegree_eq_top_iff`,
    `outDegree_attained`, `outDegree_eq_top_iff`.

-/

@[expose] public section

namespace Papers.arxiv_2412_01514

open Digraph Finset Function Relation Set

section RaySegmentsAndDipaths
variable {V : Type*} {D : Digraph V}

lemma reflTransGen_mono_rel {R₁ R₂ : V → V → Prop} (h : ∀ u v, R₁ u v → R₂ u v)
    {a b : V} (hw : ReflTransGen R₁ a b) : ReflTransGen R₂ a b := by
  induction hw with | refl => exact .refl | tail _ hadj ih => exact ih.tail (h _ _ hadj)

lemma paramRay_reflTransGen_iff (r : ParamRay D) (a b : ℕ) :
    ReflTransGen r.toSubgraph.Adj (r a) (r b) ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun hab ↦ ?_⟩
  · generalize hx : r a = x, hy : r b = y at h
    induction h generalizing a b with
    | refl => cases r.injective' (hx.trans hy.symm); exact le_rfl
    | tail _ hadj ih =>
      rcases hadj with ⟨n, hn, hm⟩; cases r.injective' (hm.trans hy.symm)
      exact (ih a n hx hn).trans (Nat.le_succ _)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact .refl
    | succ d ih => exact (ih (Nat.le_add_right a d)).tail ⟨a + d, rfl, by ring_nf⟩

lemma subgraph_rayInit_eq (R : Subgraph D) (x : V) :
    R.rayInit x = R ⊓ D.induceSubgraph {z ∈ R.verts | ReflTransGen R.Adj z x} := rfl
lemma subgraph_segment_eq (H : Subgraph D) (x y : V) :
    H.segment x y =
      H ⊓ D.induceSubgraph {z ∈ H.verts | ReflTransGen H.Adj x z ∧ ReflTransGen H.Adj z y} := rfl
lemma paramDipath_startVertex_eq (p : ParamDipath D) : p.startVertex = p.toFun 0 := rfl
lemma paramDipath_endVertex_eq (p : ParamDipath D) :
    p.endVertex = p.toFun (Fin.last p.len) := rfl
lemma end_rays_eq (ω : D.End) :
    ω.rays = {R | R.IsRay ∧ ∃ h : R.IsRay ∨ R.IsAntiRay, End.mk R h = ω} := rfl
lemma end_antiRays_eq (ω : D.End) :
    ω.antiRays = {Q | Q.IsAntiRay ∧ ∃ h : Q.IsRay ∨ Q.IsAntiRay, End.mk Q h = ω} := rfl
lemma end_inDegree_eq (ω : D.End) :
    ω.inDegree =
      ⨆ (ℱ : Set (Subgraph D)) (_ : ℱ ⊆ ω.rays) (_ : ℱ.Pairwise Subgraph.VertexDisjoint),
        ℱ.encard := rfl

lemma paramRay_rayInit_verts (r : ParamRay D) (a : ℕ) :
    (r.toSubgraph.rayInit (r a)).verts = {v | ∃ t ≤ a, r t = v} := by
  ext v
  simp only [subgraph_rayInit_eq, Subgraph.verts_inf, induceSubgraph_verts,
    ParamRay.toSubgraph_verts, mem_inter_iff, mem_ofPred_eq, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨t, rfl⟩, -, hta⟩; exact ⟨t, (paramRay_reflTransGen_iff r t a).mp hta, rfl⟩
  · rintro ⟨t, hta, rfl⟩; exact ⟨⟨t, rfl⟩, ⟨t, rfl⟩, (paramRay_reflTransGen_iff r t a).mpr hta⟩

lemma paramRay_rayInit_verts_finite (r : ParamRay D) (a : ℕ) :
    (r.toSubgraph.rayInit (r a)).verts.Finite := by
  rw [paramRay_rayInit_verts]
  exact ((Set.finite_le_nat a).image r.toFun).subset (by rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩)

lemma paramRay_rayInit_le (r : ParamRay D) (a : ℕ) :
    r.toSubgraph.rayInit (r a) ≤ r.toSubgraph :=
  inf_le_left (a := r.toSubgraph) (b := D.induceSubgraph _)

lemma paramRay_segment_verts (r : ParamRay D) (a b : ℕ) :
    (r.toSubgraph.segment (r a) (r b)).verts = {v | ∃ t, a ≤ t ∧ t ≤ b ∧ r t = v} := by
  ext v
  simp only [subgraph_segment_eq, Subgraph.verts_inf, induceSubgraph_verts,
    ParamRay.toSubgraph_verts, mem_inter_iff, mem_ofPred_eq, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨t, rfl⟩, -, hat, htb⟩
    exact ⟨t, (paramRay_reflTransGen_iff r a t).mp hat,
      (paramRay_reflTransGen_iff r t b).mp htb, rfl⟩
  · rintro ⟨t, hat, htb, rfl⟩
    exact ⟨⟨t, rfl⟩, ⟨t, rfl⟩, (paramRay_reflTransGen_iff r a t).mpr hat,
      (paramRay_reflTransGen_iff r t b).mpr htb⟩

lemma paramRay_segment_verts_finite (r : ParamRay D) (a b : ℕ) :
    (r.toSubgraph.segment (r a) (r b)).verts.Finite := by
  rw [paramRay_segment_verts]
  exact ((Set.finite_le_nat b).image r.toFun).subset
    (by rintro _ ⟨t, _, htb, rfl⟩; exact ⟨t, htb, rfl⟩)

lemma paramRay_segment_le (r : ParamRay D) (x y : V) :
    r.toSubgraph.segment x y ≤ r.toSubgraph :=
  inf_le_left (a := r.toSubgraph) (b := D.induceSubgraph _)

lemma paramRay_segment_reflTransGen (r : ParamRay D) {a b : ℕ} (hab : a ≤ b) :
    ReflTransGen (r.toSubgraph.segment (r a) (r b)).Adj (r a) (r b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact .refl
  | succ d ih =>
    have hsub : r.toSubgraph.segment (r a) (r (a + d)) ≤
        r.toSubgraph.segment (r a) (r (a + (d + 1))) := by
      refine ⟨fun v hv ↦ ?_, fun u v hadj ↦ ?_⟩
      · simp only [subgraph_segment_eq, Subgraph.verts_inf, induceSubgraph_verts,
          mem_inter_iff, mem_ofPred_eq] at hv ⊢
        exact ⟨hv.1, hv.2.1, hv.2.2.1,
          hv.2.2.2.trans ((paramRay_reflTransGen_iff r (a + d) (a + (d + 1))).mpr (by omega))⟩
      · simp only [subgraph_segment_eq, Subgraph.adj_inf, induceSubgraph_adj,
          mem_ofPred_eq] at hadj ⊢
        have hstep_rt := (paramRay_reflTransGen_iff r (a + d) (a + (d + 1))).mpr (by omega)
        exact ⟨hadj.1, ⟨hadj.2.1.1, hadj.2.1.2.1, hadj.2.1.2.2.trans hstep_rt⟩,
          ⟨hadj.2.2.1.1, hadj.2.2.1.2.1, hadj.2.2.1.2.2.trans hstep_rt⟩, hadj.2.2.2⟩
    have hstep : (r.toSubgraph.segment (r a) (r (a + (d + 1)))).Adj
        (r (a + d)) (r (a + (d + 1))) := by
      simp only [subgraph_segment_eq, Subgraph.adj_inf, induceSubgraph_adj,
        ParamRay.toSubgraph_adj, mem_ofPred_eq]
      refine ⟨⟨a + d, rfl, by ring_nf⟩,
        ⟨⟨a + d, rfl⟩, (paramRay_reflTransGen_iff r a (a + d)).mpr (Nat.le_add_right a d),
         (paramRay_reflTransGen_iff r (a + d) (a + (d + 1))).mpr (by omega)⟩,
        ⟨⟨a + (d + 1), rfl⟩, (paramRay_reflTransGen_iff r a (a + (d + 1))).mpr (by omega),
         (paramRay_reflTransGen_iff r (a + (d + 1)) (a + (d + 1))).mpr le_rfl⟩,
        by simpa [Nat.add_assoc] using r.adj' (a + d)⟩
    exact (reflTransGen_mono_rel (fun _ _ h ↦ hsub.2 h) (ih (Nat.le_add_right a d))).tail hstep

lemma paramRay_rayTail_inter_rayInit (r : ParamRay D) (a : ℕ) :
    (r.toSubgraph.rayTail (r a)).verts ∩ (r.toSubgraph.rayInit (r a)).verts = {r a} := by
  rw [ParamRay.rayTail_eq, paramRay_rayInit_verts]
  ext v
  simp only [ParamRay.toSubgraph_verts, mem_inter_iff, Set.mem_range, mem_ofPred_eq,
    mem_singleton_iff]
  refine ⟨?_, by rintro rfl; exact ⟨⟨0, by simp⟩, ⟨a, le_rfl, rfl⟩⟩⟩
  rintro ⟨⟨n, rfl⟩, ⟨t, hta, ht⟩⟩
  have hle : n + a ≤ a := by cases r.injective' ht; exact hta
  have hn0 : n = 0 := by omega
  subst hn0; simp

lemma exists_paramRay_index_gt_finite (r : ParamRay D) (U : Set V) (hU : U.Finite)
    (k₀ : ℕ) : ∃ k : ℕ, k₀ < k ∧ ∀ t : ℕ, r t ∈ U → t < k := by
  classical
  have hpre : {t : ℕ | r t ∈ U}.Finite := hU.preimage r.injective'.injOn
  obtain ⟨Sf, hSf⟩ := hpre.exists_finset_coe
  refine ⟨max (k₀ + 1) (Sf.sup id + 1), by omega, fun t htU ↦ ?_⟩
  have htS : t ∈ Sf := Finset.mem_coe.mp (by rw [hSf]; exact htU)
  have hle : t ≤ Sf.sup id := Finset.le_sup (f := id) htS
  omega

lemma paramDipath_startVertex_eq_of_toSubgraph_eq {p₁ p₂ : ParamDipath D}
    (h : p₁.toSubgraph = p₂.toSubgraph) : p₁.startVertex = p₂.startVertex := by
  have hv : p₁.startVertex ∈ p₂.toSubgraph.verts := by rw [← h]; exact ⟨0, rfl⟩
  rcases hv with ⟨k, hk⟩
  by_cases hk0 : k = 0
  · subst hk0; exact hk.symm
  · have hk_pos : 0 < k.1 := Fin.pos_of_ne_zero hk0
    let j : Fin p₂.len := ⟨k.1 - 1, by omega⟩
    have hadj₂ : p₂.toSubgraph.Adj (p₂.toFun j.castSucc) p₁.startVertex :=
      ⟨j, rfl, (Fin.ext (by dsimp [j]; omega) : j.succ = k).symm ▸ hk⟩
    rw [← h] at hadj₂; rcases hadj₂ with ⟨i, _, hi⟩
    have hidx := congrArg Fin.val (p₁.injective' hi); dsimp at hidx; omega

lemma paramDipath_endVertex_eq_of_toSubgraph_eq {p₁ p₂ : ParamDipath D}
    (h : p₁.toSubgraph = p₂.toSubgraph) : p₁.endVertex = p₂.endVertex := by
  have hv : p₁.endVertex ∈ p₂.toSubgraph.verts := by rw [← h]; exact ⟨Fin.last p₁.len, rfl⟩
  rcases hv with ⟨k, hk⟩
  by_cases hkl : k = Fin.last p₂.len
  · subst hkl; exact hk.symm
  · have hk_lt : k.1 < p₂.len := by
      have : k.1 ≠ p₂.len := fun heq ↦ hkl (Fin.ext heq); omega
    let j : Fin p₂.len := ⟨k.1, hk_lt⟩
    have hadj₂ : p₂.toSubgraph.Adj p₁.endVertex (p₂.toFun j.succ) :=
      ⟨j, (rfl : j.castSucc = k).symm ▸ hk, rfl⟩
    rw [← h] at hadj₂; rcases hadj₂ with ⟨i, hi, _⟩
    have hidx := congrArg Fin.val (p₁.injective' hi); dsimp [Fin.last] at hidx; omega

/-- Concatenation `r[0..a] ⧺ p ⧺ q[b..∞)` of an initial ray segment, a dipath, and a ray tail. -/
def concatParamRay (r : ParamRay D) (a : ℕ) (p : ParamDipath D) (q : ParamRay D) (b : ℕ)
    (hp_start : p.startVertex = r a) (hp_end : p.endVertex = q b)
    (hdisj_rp : (r.toSubgraph.rayInit (r a)).verts ∩ p.toSubgraph.verts = {r a})
    (hdisj_pq : p.toSubgraph.verts ∩ (q.toSubgraph.rayTail (q b)).verts = {q b})
    (hdisj_rq : Disjoint (r.toSubgraph.rayInit (r a)).verts
      (q.toSubgraph.rayTail (q b)).verts) : ParamRay D where
  toFun n :=
    if h1 : n ≤ a then r n
    else if h2 : n ≤ a + p.len then p.toFun ⟨n - a, by omega⟩
    else q (b + (n - (a + p.len)))
  injective' := by
    have hmem_R : ∀ {n}, n ≤ a → r n ∈ (r.toSubgraph.rayInit (r a)).verts := fun {n} hn ↦ by
      rw [paramRay_rayInit_verts]; exact ⟨n, hn, rfl⟩
    have hmem_P : ∀ {n} (hn : n - a < p.len + 1), p.toFun ⟨n - a, hn⟩ ∈ p.toSubgraph.verts :=
      fun {n} hn ↦ ⟨⟨n - a, hn⟩, rfl⟩
    have hmem_Q : ∀ {n}, q (b + n) ∈ (q.toSubgraph.rayTail (q b)).verts := fun {n} ↦ by
      rw [ParamRay.rayTail_eq]; exact ⟨n, by ring_nf⟩
    intro m n heq
    rcases le_or_gt m a with hm1 | hm1 <;> rcases le_or_gt n a with hn1 | hn1
    · simp only [hm1, hn1, ↓reduceDIte] at heq; exact r.injective' heq
    · have hn1' : ¬n ≤ a := not_le.mpr hn1
      rcases le_or_gt n (a + p.len) with hn2 | hn2
      · simp only [hm1, hn1', hn2, ↓reduceDIte] at heq
        have hin : r m ∈ (r.toSubgraph.rayInit (r a)).verts ∩ p.toSubgraph.verts :=
          ⟨hmem_R hm1, heq ▸ hmem_P _⟩
        rw [hdisj_rp, mem_singleton_iff] at hin
        have hidx0 := congrArg Fin.val
          (p.injective' (heq.symm.trans (hin.trans hp_start.symm))); dsimp at hidx0; omega
      · simp only [hm1, hn1', not_le.mpr hn2, ↓reduceDIte] at heq
        exact (Set.disjoint_left.mp hdisj_rq (hmem_R hm1) (heq ▸ hmem_Q)).elim
    · have hm1' : ¬m ≤ a := not_le.mpr hm1
      rcases le_or_gt m (a + p.len) with hm2 | hm2
      · simp only [hm1', hm2, hn1, ↓reduceDIte] at heq
        have hin : r n ∈ (r.toSubgraph.rayInit (r a)).verts ∩ p.toSubgraph.verts :=
          ⟨hmem_R hn1, heq.symm ▸ hmem_P _⟩
        rw [hdisj_rp, mem_singleton_iff] at hin
        have hidx0 := congrArg Fin.val
          (p.injective' (heq.trans (hin.trans hp_start.symm))); dsimp at hidx0; omega
      · simp only [hm1', not_le.mpr hm2, hn1, ↓reduceDIte] at heq
        exact (Set.disjoint_left.mp hdisj_rq (hmem_R hn1) (heq.symm ▸ hmem_Q)).elim
    · have hm1' : ¬m ≤ a := not_le.mpr hm1; have hn1' : ¬n ≤ a := not_le.mpr hn1
      rcases le_or_gt m (a + p.len) with hm2 | hm2 <;>
        rcases le_or_gt n (a + p.len) with hn2 | hn2
      · simp only [hm1', hm2, hn1', hn2, ↓reduceDIte] at heq
        have hidx := congrArg Fin.val (p.injective' heq); dsimp at hidx; omega
      · simp only [hm1', hm2, hn1', not_le.mpr hn2, ↓reduceDIte] at heq
        have hin : q (b + (n - (a + p.len))) ∈
            p.toSubgraph.verts ∩ (q.toSubgraph.rayTail (q b)).verts := ⟨heq ▸ hmem_P _, hmem_Q⟩
        rw [hdisj_pq, mem_singleton_iff] at hin; have h0 := q.injective' hin; omega
      · simp only [hm1', not_le.mpr hm2, hn1', hn2, ↓reduceDIte] at heq
        have hin : q (b + (m - (a + p.len))) ∈
            p.toSubgraph.verts ∩ (q.toSubgraph.rayTail (q b)).verts :=
          ⟨heq.symm ▸ hmem_P _, hmem_Q⟩
        rw [hdisj_pq, mem_singleton_iff] at hin; have h0 := q.injective' hin; omega
      · simp only [hm1', not_le.mpr hm2, hn1', not_le.mpr hn2, ↓reduceDIte] at heq
        have := q.injective' heq; omega
  adj' n := by
    by_cases h1 : n ≤ a
    · by_cases h2 : n + 1 ≤ a
      · simp only [h1, h2, ↓reduceDIte]; exact r.adj' n
      · have hna : n = a := by omega
        subst hna
        by_cases h3 : n + 1 ≤ n + p.len
        · simp only [le_rfl, h2, h3, ↓reduceDIte]; rw [← hp_start]
          have hidx : (⟨n + 1 - n, by omega⟩ : Fin (p.len + 1)) =
              (⟨0, by omega⟩ : Fin p.len).succ := by ext; simp
          rw [hidx]; exact p.adj' ⟨0, by omega⟩
        · have hlen0 : p.len = 0 := by omega
          simp only [le_rfl, h2, h3, ↓reduceDIte]
          have hlast0 : Fin.last p.len = (0 : Fin (p.len + 1)) := Fin.ext (by simp [hlen0])
          have hqb : r n = q b := hp_start.symm.trans
            ((by simp [paramDipath_startVertex_eq, paramDipath_endVertex_eq, hlast0] :
              p.startVertex = p.endVertex).trans hp_end)
          rw [hqb, show b + (n + 1 - (n + p.len)) = b + 1 by omega]; exact q.adj' b
    · have h2 : ¬n + 1 ≤ a := by omega
      by_cases h3 : n ≤ a + p.len
      · by_cases h4 : n + 1 ≤ a + p.len
        · simp only [h1, h2, h3, h4, ↓reduceDIte]
          have hidx1 : (⟨n + 1 - a, by omega⟩ : Fin (p.len + 1)) =
              (⟨n - a, by omega⟩ : Fin p.len).succ := by ext; simp; omega
          rw [hidx1]; exact p.adj' ⟨n - a, by omega⟩
        · have hne : n = a + p.len := by omega
          subst hne; simp only [h1, h2, h3, h4, ↓reduceDIte]
          have hlast : (⟨a + p.len - a, by omega⟩ : Fin (p.len + 1)) = Fin.last p.len := by
            ext; simp
          rw [hlast]; change D.Adj p.endVertex _; rw [hp_end]
          rw [show b + (a + p.len + 1 - (a + p.len)) = b + 1 by omega]; exact q.adj' b
      · have h4 : ¬n + 1 ≤ a + p.len := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
        rw [show b + (n + 1 - (a + p.len)) = b + (n - (a + p.len)) + 1 by omega]
        exact q.adj' (b + (n - (a + p.len)))

lemma concatParamRay_apply_le (r : ParamRay D) (a : ℕ) (p : ParamDipath D) (q : ParamRay D)
    (b : ℕ) (hp_start : p.startVertex = r a) (hp_end : p.endVertex = q b)
    (hdisj_rp : (r.toSubgraph.rayInit (r a)).verts ∩ p.toSubgraph.verts = {r a})
    (hdisj_pq : p.toSubgraph.verts ∩ (q.toSubgraph.rayTail (q b)).verts = {q b})
    (hdisj_rq : Disjoint (r.toSubgraph.rayInit (r a)).verts
      (q.toSubgraph.rayTail (q b)).verts) {t : ℕ} (ht : t ≤ a) :
    concatParamRay r a p q b hp_start hp_end hdisj_rp hdisj_pq hdisj_rq t = r t := by
  simp [concatParamRay, ht]

lemma concatParamRay_verts (r : ParamRay D) (a : ℕ) (p : ParamDipath D) (q : ParamRay D)
    (b : ℕ) (hp_start : p.startVertex = r a) (hp_end : p.endVertex = q b)
    (hdisj_rp : (r.toSubgraph.rayInit (r a)).verts ∩ p.toSubgraph.verts = {r a})
    (hdisj_pq : p.toSubgraph.verts ∩ (q.toSubgraph.rayTail (q b)).verts = {q b})
    (hdisj_rq : Disjoint (r.toSubgraph.rayInit (r a)).verts
      (q.toSubgraph.rayTail (q b)).verts) :
    (concatParamRay r a p q b hp_start hp_end hdisj_rp hdisj_pq hdisj_rq).toSubgraph.verts =
      (r.toSubgraph.rayInit (r a)).verts ∪ p.toSubgraph.verts ∪
        (q.toSubgraph.rayTail (q b)).verts := by
  rw [ParamRay.toSubgraph_verts, paramRay_rayInit_verts, ParamRay.rayTail_eq,
    ParamDipath.toSubgraph_verts, ParamRay.toSubgraph_verts]
  ext v; simp only [Set.mem_range, mem_union, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩; dsimp [concatParamRay]
    split_ifs with h1 h2
    · exact .inl (.inl ⟨n, h1, rfl⟩)
    · exact .inl (.inr ⟨⟨n - a, by omega⟩, rfl⟩)
    · exact .inr ⟨n - (a + p.len), by ring_nf⟩
  · rintro ((⟨t, hta, rfl⟩ | ⟨i, rfl⟩) | ⟨k, rfl⟩)
    · refine ⟨t, ?_⟩; simp [concatParamRay, hta]
    · by_cases hi0 : i.1 = 0
      · have hi_eq : i = 0 := Fin.ext hi0; subst hi_eq
        refine ⟨a, ?_⟩; simp [concatParamRay, ← hp_start, paramDipath_startVertex_eq]
      · refine ⟨a + i.1, ?_⟩
        simp [concatParamRay, show ¬a + i.1 ≤ a by omega, show a + i.1 ≤ a + p.len by omega]
    · by_cases hk0 : k = 0
      · subst hk0
        by_cases hlen0 : p.len = 0
        · refine ⟨a, ?_⟩
          have hlast0 : Fin.last p.len = (0 : Fin (p.len + 1)) := Fin.ext (by simp [hlen0])
          have hqb : q (0 + b) = r a := by
            calc q (0 + b) = q b := by simp
              _ = p.endVertex := hp_end.symm
              _ = p.startVertex := by
                  simp [paramDipath_startVertex_eq, paramDipath_endVertex_eq, hlast0]
              _ = r a := hp_start
          simp only [concatParamRay, le_rfl, ↓reduceDIte]; exact hqb.symm
        · refine ⟨a + p.len, ?_⟩
          have hlast : (⟨a + p.len - a, by omega⟩ : Fin (p.len + 1)) = Fin.last p.len := by
            ext; simp
          simp only [concatParamRay, show ¬a + p.len ≤ a by omega, ↓reduceDIte, le_rfl, hlast]
          calc p.toFun (Fin.last p.len) = p.endVertex := rfl
            _ = q b := hp_end
            _ = q (0 + b) := by simp
      · refine ⟨a + p.len + k, ?_⟩
        simp only [concatParamRay, show ¬a + p.len + k ≤ a by omega,
          show ¬a + p.len + k ≤ a + p.len by omega, ↓reduceDIte]; congr 1; omega

lemma concatParamRay_rayTail_eq (r : ParamRay D) (a : ℕ) (p : ParamDipath D)
    (q : ParamRay D) (b : ℕ) (hp_start : p.startVertex = r a) (hp_end : p.endVertex = q b)
    (hdisj_rp : (r.toSubgraph.rayInit (r a)).verts ∩ p.toSubgraph.verts = {r a})
    (hdisj_pq : p.toSubgraph.verts ∩ (q.toSubgraph.rayTail (q b)).verts = {q b})
    (hdisj_rq : Disjoint (r.toSubgraph.rayInit (r a)).verts
      (q.toSubgraph.rayTail (q b)).verts) :
    let rc := concatParamRay r a p q b hp_start hp_end hdisj_rp hdisj_pq hdisj_rq
    rc.toSubgraph.rayTail (rc (a + p.len + 1)) = q.toSubgraph.rayTail (q (b + 1)) := by
  intro rc; rw [ParamRay.rayTail_eq, ParamRay.rayTail_eq]; congr 1; ext n
  have hb : b + (n + (a + p.len + 1) - (a + p.len)) = n + (b + 1) := by omega
  simp [rc, concatParamRay, show ¬n + (a + p.len + 1) ≤ a by omega,
    show ¬n + (a + p.len + 1) ≤ a + p.len by omega, hb]

/-- Increasing coherent union `t ↦ r t t` of parameterized rays along initial segments. -/
def limitParamRay (r : ℕ → ParamRay D) (a : ℕ → ℕ)
    (ha : ∀ m, a m < a (m + 1))
    (hcoh : ∀ m, ∀ t ≤ a m, r (m + 1) t = r m t) : ParamRay D where
  toFun t := r t t
  injective' := by
    have ha_self : ∀ m, m ≤ a m :=
      Nat.rec (Nat.zero_le _) fun m ih ↦ Nat.succ_le_of_lt (lt_of_le_of_lt ih (ha m))
    have hcoh_add : ∀ m d, ∀ t ≤ a m, r (m + d) t = r m t := by
      intro m d; induction d with
      | zero => intro t _; rfl
      | succ d ih =>
        intro t ht
        have ha_le : a m ≤ a (m + d) := by
          clear ih ht; induction d with
          | zero => exact le_rfl | succ d ihd => exact ihd.trans (le_of_lt (ha (m + d)))
        rw [show m + (d + 1) = (m + d) + 1 by omega, hcoh (m + d) t (ht.trans ha_le), ih t ht]
    intro t₁ t₂ heq; let m := max t₁ t₂
    obtain ⟨d₁, hd₁⟩ := Nat.exists_eq_add_of_le (le_max_left t₁ t₂)
    obtain ⟨d₂, hd₂⟩ := Nat.exists_eq_add_of_le (le_max_right t₁ t₂)
    have h1 : r m t₁ = r t₁ t₁ := by
      rw [show m = t₁ + d₁ from hd₁]; exact hcoh_add t₁ d₁ t₁ (ha_self t₁)
    have h2 : r m t₂ = r t₂ t₂ := by
      rw [show m = t₂ + d₂ from hd₂]; exact hcoh_add t₂ d₂ t₂ (ha_self t₂)
    exact (r m).injective' (h1.trans (heq.trans h2.symm))
  adj' t := by
    have ha_self : t ≤ a t :=
      Nat.rec (Nat.zero_le _) (fun k ih ↦ Nat.succ_le_of_lt (lt_of_le_of_lt ih (ha k))) t
    rw [← hcoh t t ha_self]; exact (r (t + 1)).adj' t

lemma limitParamRay_rayInit_le (r : ℕ → ParamRay D) (a : ℕ → ℕ)
    (ha : ∀ m, a m < a (m + 1))
    (hcoh : ∀ m, ∀ t ≤ a m, r (m + 1) t = r m t) (m : ℕ) :
    (r m).toSubgraph.rayInit (r m (a m)) ≤
      (limitParamRay r a ha hcoh).toSubgraph := by
  have ha_self : ∀ k, k ≤ a k :=
    Nat.rec (Nat.zero_le _) fun k ih ↦ Nat.succ_le_of_lt (lt_of_le_of_lt ih (ha k))
  have ha_add : ∀ k d, a k ≤ a (k + d) := by
    intro k d; induction d with
    | zero => exact le_rfl
    | succ d ih => exact ih.trans (le_of_lt (ha (k + d)))
  have hcoh_add : ∀ k d, ∀ t ≤ a k, r (k + d) t = r k t := by
    intro k d; induction d with
    | zero => intro t _; rfl
    | succ d ih =>
      intro t ht; rw [show k + (d + 1) = (k + d) + 1 by omega,
        hcoh (k + d) t (ht.trans (ha_add k d)), ih t ht]
  have hcoh_le : ∀ k₁ k₂, k₁ ≤ k₂ → ∀ t ≤ a k₁, r k₂ t = r k₁ t := fun k₁ k₂ hle t ht ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; exact hcoh_add k₁ d t ht
  have hdiag : ∀ t ≤ a m, r m t = r t t := fun t ht ↦
    if htm : t ≤ m then hcoh_le t m htm t (ha_self t) else (hcoh_le m t (by omega) t ht).symm
  refine ⟨fun v hv ↦ ?_, fun u v hadj ↦ ?_⟩
  · rw [paramRay_rayInit_verts] at hv; rcases hv with ⟨t, hta, rfl⟩; exact ⟨t, (hdiag t hta).symm⟩
  · simp only [subgraph_rayInit_eq, Subgraph.adj_inf, induceSubgraph_adj,
      ParamRay.toSubgraph_adj, mem_ofPred_eq] at hadj
    rcases hadj with ⟨⟨t, rfl, rfl⟩, -, ⟨-, ht1a⟩, _⟩
    have ht_lt : t < a m := by
      have hle := (paramRay_reflTransGen_iff (r m) (t + 1) (a m)).mp ht1a; omega
    exact ⟨t, (hdiag t (by omega)).symm, (hdiag (t + 1) (by omega)).symm⟩

lemma exists_abDipath_of_reflTransGen {H : Subgraph D} {A B : Set V} {a b : V}
    (haA : a ∈ A) (haH : a ∈ H.verts) (hbB : b ∈ B) (hreach : ReflTransGen H.Adj a b) :
    ∃ p : ParamDipath D, p.toSubgraph.IsABDipath A B ∧ p.toSubgraph ≤ H := by
  have hbH : b ∈ H.verts := by
    induction hreach with | refl => exact haH | tail _ hadj _ => exact (H.adj_verts hadj).2
  have hwalk : TauCeti.ReachableAvoiding H.spanningCoe.AdjHom ∅ a b := by
    clear hbB hbH
    induction hreach with
    | refl => exact TauCeti.ReachableAvoiding.refl (Set.notMem_empty a)
    | tail _ hadj ih => exact ih.tail ⟨hadj⟩ (Set.notMem_empty _)
  have hnot_sep : ¬SeparatesVertices H.spanningCoe (A ∩ H.verts) (B ∩ H.verts) ∅ := fun hsep ↦
    (separatesVertices_iff_not_reachableAvoiding H.spanningCoe (A ∩ H.verts) (B ∩ H.verts) ∅).mp
      hsep a ⟨haA, haH⟩ b ⟨hbB, hbH⟩ hwalk
  have hmin : ∀ S : Set V, SeparatesVertices H.spanningCoe (A ∩ H.verts) (B ∩ H.verts) S →
      ((1 : ℕ) : ℕ∞) ≤ S.encard := by
    intro S hsep; by_contra hlt
    have h0 : S.encard = 0 := Order.lt_one_iff.mp (not_le.mp hlt)
    rw [Set.encard_eq_zero] at h0; subst h0; exact hnot_sep hsep
  obtain ⟨P, hP, _⟩ :=
    (exists_disjoint_abDipaths_iff_forall_le_encard_separator
      H.spanningCoe (A ∩ H.verts) (B ∩ H.verts) 1).mpr hmin
  rcases hP 0 with ⟨pH, -, hpH_start, hpH_end, hpH_int⟩
  let p : ParamDipath D :=
    { len := pH.len, toFun := pH.toFun, injective' := pH.injective',
      adj' := fun i ↦ H.adj_sub (pH.adj' i) }
  refine ⟨p, ⟨p, rfl, hpH_start.1, hpH_end.1, fun i hi0 hil ↦ ?_⟩, ?_⟩
  · dsimp only [p] at i hi0 hil
    have hi_pos : 0 < i.1 := Fin.pos_of_ne_zero hi0
    obtain ⟨j, hj⟩ : ∃ j : Fin pH.len, j.succ = i :=
      ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    have hi_memH : pH.toFun i ∈ H.verts := by rw [← hj]; exact (H.adj_verts (pH.adj' j)).2
    have hnot := hpH_int i hi0 hil
    exact ⟨fun ha ↦ hnot.1 ⟨ha, hi_memH⟩, fun hb ↦ hnot.2 ⟨hb, hi_memH⟩⟩
  · refine ⟨?_, fun u v h ↦ ?_⟩
    · rintro _ ⟨i, rfl⟩
      dsimp only [p] at i
      by_cases hi0 : i = 0
      · subst hi0; exact hpH_start.2
      · have hi_pos : 0 < i.1 := Fin.pos_of_ne_zero hi0
        obtain ⟨j, hj⟩ : ∃ j : Fin pH.len, j.succ = i :=
          ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
        rw [← hj]; exact (H.adj_verts (pH.adj' j)).2
    · dsimp only [p] at h; rcases h with ⟨i, rfl, rfl⟩; exact pH.adj' i

lemma paramDipath_reflTransGen (p : ParamDipath D) :
    ReflTransGen p.toSubgraph.Adj p.startVertex p.endVertex := by
  have hp_walk : ∀ idx : Fin (p.len + 1),
      ReflTransGen p.toSubgraph.Adj (p.toFun 0) (p.toFun idx) := by
    intro idx; obtain ⟨val, hval⟩ := idx
    induction val with
    | zero => exact .refl
    | succ val ih => exact (ih (by omega)).tail ⟨⟨val, by omega⟩, rfl, rfl⟩
  exact hp_walk (Fin.last p.len)

lemma exists_fin_abDipath_disjoint {R₁ R₂ : Subgraph D}
    (hdom : RayDominates D R₁ R₂) {U : Set V} (hU : U.Finite) (n : ℕ) :
    ∃ P : Fin n → ParamDipath D,
      (∀ k, (P k).toSubgraph.IsABDipath R₁.verts R₂.verts) ∧
      (Pairwise fun k₁ k₂ ↦ ((P k₁).toSubgraph).VertexDisjoint ((P k₂).toSubgraph)) ∧
      (∀ k, Disjoint (P k).toSubgraph.verts U) := by
  classical
  obtain ⟨Uf, hUf⟩ := hU.exists_finset_coe
  have hU_ncard : U.ncard = Uf.card := by rw [← hUf, Set.ncard_coe_finset]
  obtain ⟨P, hP, hdisj⟩ := (rayDominates_iff_forall_fin D R₁ R₂).mp hdom (U.ncard + n)
  let bad : Finset (Fin (U.ncard + n)) := Finset.univ.filter fun i ↦ ¬Disjoint (P i).verts U
  have hbad_le : bad.card ≤ U.ncard := by
    have hex : ∀ b : bad, ∃ u : Uf, u.1 ∈ (P b.1).verts := fun b ↦ by
      obtain ⟨u, huP, huU⟩ := Set.not_disjoint_iff.mp (Finset.mem_filter.mp b.2).2
      exact ⟨⟨u, Finset.mem_coe.mp (hUf ▸ huU)⟩, huP⟩
    choose φ hφ using hex
    have hφ_inj : Function.Injective φ := fun b₁ b₂ heq ↦ by
      apply Subtype.ext; by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (hφ b₁) ((congrArg Subtype.val heq) ▸ hφ b₂)
    have hle := Fintype.card_le_of_injective φ hφ_inj
    simp only [Fintype.card_coe] at hle; omega
  let good : Finset (Fin (U.ncard + n)) := Finset.univ \ bad
  have hgood_ge : n ≤ good.card := by
    have hcard : good.card = (Finset.univ : Finset (Fin (U.ncard + n))).card - bad.card :=
      Finset.card_sdiff_of_subset (Finset.subset_univ bad)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard; omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hgood_ge
  let emb : Fin n ↪ Fin (U.ncard + n) :=
    (S.equivFinOfCardEq hS_card).symm.toEmbedding.trans (Function.Embedding.subtype _)
  choose p hp_eq _ using fun i ↦ hP i
  refine ⟨fun k ↦ p (emb k),
    fun k ↦ by dsimp only; rw [hp_eq]; exact hP (emb k),
    fun k₁ k₂ hne ↦ by dsimp only; rw [hp_eq, hp_eq]; exact hdisj (emb.injective.ne hne),
    fun k ↦ ?_⟩
  dsimp only; rw [hp_eq]
  have hnot_bad : emb k ∉ bad :=
    (Finset.mem_sdiff.mp (hS_sub ((S.equivFinOfCardEq hS_card).symm k).2)).2
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot_bad
  exact hnot_bad

lemma exists_abDipath_disjoint {R₁ R₂ : Subgraph D}
    (hdom : RayDominates D R₁ R₂) {U : Set V} (hU : U.Finite) :
    ∃ p : ParamDipath D,
      p.toSubgraph.IsABDipath R₁.verts R₂.verts ∧ Disjoint p.toSubgraph.verts U := by
  obtain ⟨P, hP, _, hdisjU⟩ := exists_fin_abDipath_disjoint hdom hU 1
  exact ⟨P 0, hP 0, hdisjU 0⟩

end RaySegmentsAndDipaths

section EndDegreeRays
variable {V : Type*} {D : Digraph V}

lemma end_rays_dominate {ω : D.End} {R₁ R₂ : Subgraph D}
    (hR₁ : R₁ ∈ ω.rays) (hR₂ : R₂ ∈ ω.rays) : RayDominates D R₁ R₂ :=
  (End.le_iff_forall ω ω).mp le_rfl R₁ (.inl hR₁) R₂ (.inl hR₂)

lemma mem_rays_of_rayEquiv {ω : D.End} {R₁ R₂ : Subgraph D}
    (hR₁ : R₁ ∈ ω.rays) (hR₂_ray : R₂.IsRay) (heq : RayEquiv D R₁ R₂) : R₂ ∈ ω.rays := by
  rcases hR₁ with ⟨_, _, hmk₁⟩
  refine ⟨hR₂_ray, .inl hR₂_ray, ?_⟩
  rw [← hmk₁]; exact (Quotient.sound heq).symm

lemma rayTail_mem_rays {ω : D.End} {r : ParamRay D}
    (hr : r.toSubgraph ∈ ω.rays) (k : ℕ) :
    r.toSubgraph.rayTail (r k) ∈ ω.rays :=
  mem_rays_of_rayEquiv hr (r.toSubgraph.isRay_rayTail r.isRay_toSubgraph ⟨k, rfl⟩)
    (Quotient.exact (End.rayTail_mk r.isRay_toSubgraph ⟨k, rfl⟩)).symm

lemma rayInit_restrict_pair {R₀ : Subgraph D} (r' : ParamRay D) (a' : ℕ)
    {p₁ p₂ : ParamDipath D}
    (hp₁ : p₁.toSubgraph.IsABDipath R₀.verts r'.toSubgraph.verts)
    (hp₂ : p₂.toSubgraph.IsABDipath r'.toSubgraph.verts R₀.verts)
    (ha' : ∀ t, r' t ∈ p₁.toSubgraph.verts ∪ p₂.toSubgraph.verts → t < a') :
    p₁.toSubgraph.IsABDipath R₀.verts (r'.toSubgraph.rayInit (r' a')).verts ∧
    p₂.toSubgraph.IsABDipath (r'.toSubgraph.rayInit (r' a')).verts R₀.verts := by
  have hsub : (r'.toSubgraph.rayInit (r' a')).verts ⊆ r'.toSubgraph.verts :=
    (paramRay_rayInit_le r' a').1
  refine ⟨?_, ?_⟩
  · rcases hp₁ with ⟨q, hq_eq, hq_s, hq_e, hq_int⟩
    rcases (hq_e : q.endVertex ∈ r'.toSubgraph.verts) with ⟨t, ht⟩
    have hta : t ≤ a' := le_of_lt (ha' t (.inl (by
      rw [← hq_eq]; exact ⟨Fin.last q.len, ht.symm⟩)))
    refine ⟨q, hq_eq, hq_s, by rw [paramRay_rayInit_verts]; exact ⟨t, hta, ht⟩,
      fun k hk0 hkl ↦ ⟨(hq_int k hk0 hkl).1, fun h ↦ (hq_int k hk0 hkl).2 (hsub h)⟩⟩
  · rcases hp₂ with ⟨q, hq_eq, hq_s, hq_e, hq_int⟩
    rcases (hq_s : q.startVertex ∈ r'.toSubgraph.verts) with ⟨t, ht⟩
    have hta : t ≤ a' := le_of_lt (ha' t (.inr (by rw [← hq_eq]; exact ⟨0, ht.symm⟩)))
    refine ⟨q, hq_eq, by rw [paramRay_rayInit_verts]; exact ⟨t, hta, ht⟩, hq_e,
      fun k hk0 hkl ↦ ⟨fun h ↦ (hq_int k hk0 hkl).1 (hsub h), (hq_int k hk0 hkl).2⟩⟩

/-- Extend an injective map `σ : Fin n → Fin (n + 1)` to a permutation of `Fin (n + 1)`. -/
noncomputable def extendFinInjToEquiv {n : ℕ} (σ : Fin n → Fin (n + 1))
    (hσ : Function.Injective σ) : Fin (n + 1) ≃ Fin (n + 1) := by
  classical
  have hlt : (Finset.univ.image σ).card < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_image_of_injective _ hσ]; simp
  let y₀ : Fin (n + 1) := Classical.choose (Finset.exists_mem_notMem_of_card_lt_card hlt)
  have hy₀ : y₀ ∉ Finset.univ.image σ :=
    (Classical.choose_spec (Finset.exists_mem_notMem_of_card_lt_card hlt)).2
  let f : Fin (n + 1) → Fin (n + 1) := Fin.lastCases y₀ σ
  have hf_inj : Function.Injective f := by
    intro i j hij
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => rfl
      | cast j' =>
        simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
        exact (hy₀ (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hij.symm⟩)).elim
    | cast i' =>
      cases j using Fin.lastCases with
      | last =>
        simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
        exact (hy₀ (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hij⟩)).elim
      | cast j' =>
        simp only [f, Fin.lastCases_castSucc] at hij; exact congrArg Fin.castSucc (hσ hij)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

/-- Recursive state `(ℛ^{m+1}, X^{m+1}, 𝒫^{m+1})` at stage `m : ℕ` (`n = m + 1`). -/
private structure Stage (D : Digraph V) (ω : D.End) (R₀ : Subgraph D) (m : ℕ) where
  r : Fin (m + 1) → ParamRay D
  a : Fin (m + 1) → ℕ
  P_to : Fin (m + 1) → ParamDipath D
  P_from : Fin (m + 1) → ParamDipath D
  P_history : Set V
  hr_mem : ∀ i : Fin (m + 1), (r i).toSubgraph ∈ ω.rays
  hr_disj : Pairwise fun i j : Fin (m + 1) ↦
    ((r i).toSubgraph).VertexDisjoint ((r j).toSubgraph)
  hP_to : ∀ i : Fin (m + 1),
    (P_to i).toSubgraph.IsABDipath R₀.verts ((r i).toSubgraph.rayInit (r i (a i))).verts
  hP_from : ∀ i : Fin (m + 1),
    (P_from i).toSubgraph.IsABDipath ((r i).toSubgraph.rayInit (r i (a i))).verts R₀.verts
  hP_sub : ∀ i : Fin (m + 1),
    (P_to i).toSubgraph.verts ⊆ P_history ∧ (P_from i).toSubgraph.verts ⊆ P_history
  hP_hist_fin : P_history.Finite

private noncomputable def baseStage (ω : D.End) (R₀ : Subgraph D) (hR₀ : R₀ ∈ ω.rays) :
    Stage D ω R₀ 0 := by
  classical
  let r₀ : ParamRay D := (paramRayEquiv D).symm ⟨R₀, hR₀.1⟩
  have hr₀_eq : r₀.toSubgraph = R₀ :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R₀, hR₀.1⟩)
  have hdom : RayDominates D R₀ R₀ := end_rays_dominate hR₀ hR₀
  let ex_to := exists_abDipath_disjoint hdom Set.finite_empty
  let p_to : ParamDipath D := Classical.choose ex_to
  have hp_to_ab := (Classical.choose_spec ex_to).1
  let ex_from := exists_abDipath_disjoint hdom Set.finite_empty
  let p_from : ParamDipath D := Classical.choose ex_from
  have hp_from_ab := (Classical.choose_spec ex_from).1
  have hU_fin : (p_to.toSubgraph.verts ∪ p_from.toSubgraph.verts).Finite :=
    (hp_to_ab.isDipath.verts_finite).union (hp_from_ab.isDipath.verts_finite)
  let ex_a₀ := exists_paramRay_index_gt_finite r₀ _ hU_fin 0
  let a₀ : ℕ := Classical.choose ex_a₀
  obtain ⟨hP_to₀, hP_from₀⟩ := rayInit_restrict_pair r₀ a₀
    (by rwa [hr₀_eq]) (by rwa [hr₀_eq]) (Classical.choose_spec ex_a₀).2
  exact
    { r := fun _ ↦ r₀, a := fun _ ↦ a₀, P_to := fun _ ↦ p_to, P_from := fun _ ↦ p_from,
      P_history := p_to.toSubgraph.verts ∪ p_from.toSubgraph.verts,
      hr_mem := fun _ ↦ by rwa [hr₀_eq],
      hr_disj := fun i j hij ↦ (hij (Fin.ext (by omega))).elim,
      hP_to := fun _ ↦ hP_to₀, hP_from := fun _ ↦ hP_from₀,
      hP_sub := fun _ ↦ ⟨Set.subset_union_left, Set.subset_union_right⟩,
      hP_hist_fin := hU_fin }

private lemma exists_stepStage {ω : D.End} {R₀ : Subgraph D} (hR₀ : R₀ ∈ ω.rays)
    (hall : ∀ n : ℕ, ∃ R : Fin n → Subgraph D,
      (∀ i, R i ∈ ω.rays) ∧ Pairwise fun i j ↦ (R i).VertexDisjoint (R j))
    {m : ℕ} (s : Stage D ω R₀ m) :
    ∃ s' : Stage D ω R₀ (m + 1),
      (∀ i : Fin (m + 1), s.a i < s'.a i.castSucc) ∧
      (∀ i : Fin (m + 1), ∀ t ≤ s.a i, s'.r i.castSucc t = s.r i t) ∧
      (∀ i : Fin (m + 1),
        Disjoint (s'.P_to i.castSucc).toSubgraph.verts s.P_history ∧
        Disjoint (s'.P_from i.castSucc).toSubgraph.verts s.P_history) ∧
      s.P_history ⊆ s'.P_history := by
  classical
  -- Step 1: X = ⋃_{i=1}^n V(R^n_i x^n_i), X^n = {x^n_1, ..., x^n_n}, and tails Q_1, ..., Q_{n+1}
  let X_seg : Fin (m + 1) → Subgraph D := fun i ↦ (s.r i).toSubgraph.rayInit (s.r i (s.a i))
  let X : Set V := ⋃ i : Fin (m + 1), (X_seg i).verts
  have hX_fin : X.Finite := Set.finite_iUnion fun i ↦ paramRay_rayInit_verts_finite (s.r i) (s.a i)
  let Xn : Set V := Set.range (fun i : Fin (m + 1) ↦ s.r i (s.a i))
  have hXn_sub_X : Xn ⊆ X := by
    rintro _ ⟨i, rfl⟩; refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [paramRay_rayInit_verts]; exact ⟨s.a i, le_rfl, rfl⟩
  obtain ⟨Q_raw, hQ_raw_mem, hQ_raw_disj⟩ := hall (m + 2)
  have hex_tail : ∀ j : Fin (m + 2), ∃ q : ParamRay D,
      q.toSubgraph ∈ ω.rays ∧ q.toSubgraph ≤ Q_raw j ∧ Disjoint q.toSubgraph.verts X := by
    intro j
    let q₀ : ParamRay D := (paramRayEquiv D).symm ⟨Q_raw j, (hQ_raw_mem j).1⟩
    have hq₀_eq : q₀.toSubgraph = Q_raw j :=
      congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨Q_raw j, (hQ_raw_mem j).1⟩)
    obtain ⟨k, _, hk⟩ := exists_paramRay_index_gt_finite q₀ X hX_fin 0
    let qt : ParamRay D :=
      { toFun := fun n ↦ q₀ (n + k),
        injective' := fun _ _ h ↦ Nat.add_right_cancel (q₀.injective' h),
        adj' := fun n ↦ by simpa [Nat.add_right_comm] using q₀.adj' (n + k) }
    have hqt_eq : qt.toSubgraph = (Q_raw j).rayTail (q₀ k) := by
      rw [← hq₀_eq, ParamRay.rayTail_eq]
    have hq₀_mem : q₀.toSubgraph ∈ ω.rays := by
      rcases hQ_raw_mem j with ⟨_, _, h_mk⟩
      refine ⟨q₀.isRay_toSubgraph, .inl q₀.isRay_toSubgraph, ?_⟩
      rw [← h_mk]; exact congrArg (Quotient.mk (raySetoid D)) (Subtype.ext hq₀_eq)
    refine ⟨qt, ?_, by rw [hqt_eq]; exact (Q_raw j).rayTail_le (q₀ k), ?_⟩
    · rw [hqt_eq, ← hq₀_eq]; exact rayTail_mem_rays hq₀_mem k
    · rw [Set.disjoint_left]; rintro _ ⟨n, rfl⟩ hvX; have := hk (n + k) hvX; omega
  choose Q hQ_mem hQ_le hQ_disjX using hex_tail
  have hQ_disj : Pairwise fun j₁ j₂ : Fin (m + 2) ↦
      ((Q j₁).toSubgraph).VertexDisjoint ((Q j₂).toSubgraph) :=
    fun j₁ j₂ hne ↦ (hQ_raw_disj hne).mono (hQ_le j₁).1 (hQ_le j₂).1
  -- Step 2: Dipaths P_{i,j}^k from x^n_i R^n_i to Q_j avoiding X \ X^n
  let R_tail : Fin (m + 1) → ParamRay D := fun i ↦
    { toFun := fun n ↦ s.r i (n + s.a i),
      injective' := fun _ _ h ↦ Nat.add_right_cancel ((s.r i).injective' h),
      adj' := fun n ↦ by simpa [Nat.add_right_comm] using (s.r i).adj' (n + s.a i) }
  have hR_tail_eq : ∀ i, (R_tail i).toSubgraph = (s.r i).toSubgraph.rayTail (s.r i (s.a i)) :=
    fun i ↦ (ParamRay.rayTail_eq (s.r i) (s.a i)).symm
  have hR_tail_mem : ∀ i, (R_tail i).toSubgraph ∈ ω.rays := fun i ↦ by
    rw [hR_tail_eq]; exact rayTail_mem_rays (s.hr_mem i) (s.a i)
  have hR_tail_disj : Pairwise fun i₁ i₂ : Fin (m + 1) ↦
      ((R_tail i₁).toSubgraph).VertexDisjoint ((R_tail i₂).toSubgraph) := fun i₁ i₂ hne ↦ by
    dsimp only; rw [hR_tail_eq, hR_tail_eq]
    exact (s.hr_disj hne).mono ((s.r i₁).toSubgraph.rayTail_le _).1
      ((s.r i₂).toSubgraph.rayTail_le _).1
  have hex_Pijk : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      ∃ P : Fin (m + 1) → ParamDipath D,
        (∀ k, (P k).toSubgraph.IsABDipath
          (R_tail i).toSubgraph.verts (Q j).toSubgraph.verts) ∧
        (Pairwise fun k₁ k₂ ↦ ((P k₁).toSubgraph).VertexDisjoint ((P k₂).toSubgraph)) ∧
        (∀ k, Disjoint (P k).toSubgraph.verts (X \ Xn)) :=
    fun i j ↦ exists_fin_abDipath_disjoint (end_rays_dominate (hR_tail_mem i) (hQ_mem j))
      (hX_fin.sdiff) (m + 1)
  choose P_ijk hP_ijk_ab hP_ijk_disj hP_ijk_avoid using hex_Pijk
  -- Step 3: Last vertices h_i on R^n_i and vertices y_ℓ on Q_ℓ
  let B_P : Set V := ⋃ (i : Fin (m + 1)) (j : Fin (m + 2)) (k : Fin (m + 1)),
    (P_ijk i j k).toSubgraph.verts
  have hB_P_fin : B_P.Finite :=
    Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦ Set.finite_iUnion fun k ↦
      ((hP_ijk_ab i j k).isDipath).verts_finite
  have hex_h : ∀ i : Fin (m + 1), ∃ h : ℕ, s.a i ≤ h ∧ ∀ t : ℕ, s.r i t ∈ B_P → t < h := by
    intro i; obtain ⟨h, hgt, ht⟩ := exists_paramRay_index_gt_finite (s.r i) B_P hB_P_fin (s.a i)
    exact ⟨h, le_of_lt hgt, ht⟩
  choose h_idx hh_ge hh_gt using hex_h
  let B_all : Set V := B_P ∪ ⋃ i : Fin (m + 1),
    ((s.r i).toSubgraph.segment (s.r i (s.a i)) (s.r i (h_idx i))).verts
  have hB_all_fin : B_all.Finite := hB_P_fin.union
    (Set.finite_iUnion fun i ↦ paramRay_segment_verts_finite (s.r i) (s.a i) (h_idx i))
  have hex_y : ∀ ℓ : Fin (m + 2), ∃ y : ℕ, ∀ t : ℕ, Q ℓ t ∈ B_all → t < y := by
    intro ℓ; obtain ⟨y, _, hy⟩ := exists_paramRay_index_gt_finite (Q ℓ) B_all hB_all_fin 0
    exact ⟨y, hy⟩
  choose y_idx hy_gt using hex_y
  -- Step 4: Finite subdigraph D' and Menger separator argument
  have hiSup_verts : ∀ {n : ℕ} (H : Fin n → Subgraph D), (⨆ x, H x).verts = ⋃ x, (H x).verts := by
    intro n H; simp [iSup]
  let seg_R : Fin (m + 1) → Subgraph D := fun i ↦
    (s.r i).toSubgraph.segment (s.r i (s.a i)) (s.r i (h_idx i))
  let init_Q : Fin (m + 2) → Subgraph D := fun j ↦
    (Q j).toSubgraph.rayInit (Q j (y_idx j))
  let D' : Subgraph D :=
    (⨆ i : Fin (m + 1), seg_R i) ⊔
    (⨆ i : Fin (m + 1), ⨆ j : Fin (m + 2), ⨆ k : Fin (m + 1), (P_ijk i j k).toSubgraph) ⊔
    (⨆ j : Fin (m + 2), init_Q j)
  let Y : Set V := Set.range (fun j : Fin (m + 2) ↦ Q j (y_idx j))
  have hD'_verts : D'.verts =
      (⋃ i : Fin (m + 1), (seg_R i).verts) ∪ B_P ∪ (⋃ j : Fin (m + 2), (init_Q j).verts) := by
    simp only [D', B_P, Subgraph.verts_sup]
    rw [hiSup_verts seg_R, hiSup_verts init_Q, hiSup_verts]
    congr 1; congr 1; ext v; simp only [Set.mem_iUnion, hiSup_verts]
  have hD'_fin : D'.verts.Finite := by
    rw [hD'_verts]
    exact ((Set.finite_iUnion fun i ↦ paramRay_segment_verts_finite (s.r i) (s.a i) (h_idx i)).union
      hB_P_fin).union (Set.finite_iUnion fun j ↦ paramRay_rayInit_verts_finite (Q j) (y_idx j))
  have hD'_menger : ∀ S : Set V, SeparatesVertices D'.spanningCoe Xn Y S →
      ((m + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    intro S hsep; by_contra hlt
    have hlt' : S.encard < m + 1 := not_le.mp hlt
    have hS_fin : S.Finite := Set.encard_lt_top_iff.mp (lt_of_lt_of_le hlt' le_top)
    obtain ⟨Sf, hSf⟩ := hS_fin.exists_finset_coe
    have hSf_lt : Sf.card < m + 1 := by
      have : (Sf.card : ℕ∞) < m + 1 := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hSf]; exact hlt'
      exact Nat.cast_lt.mp this
    have hpigeon : ∀ {n : ℕ} (F : Fin n → Set V),
        Pairwise (fun a b ↦ Disjoint (F a) (F b)) → Sf.card < n → ∃ a, Disjoint (F a) S := by
      intro n F hF hlt_n; by_contra hall_a; push Not at hall_a
      have hex_s : ∀ a : Fin n, ∃ s : Sf, s.1 ∈ F a := fun a ↦ by
        obtain ⟨v, hvF, hvS⟩ := Set.not_disjoint_iff.mp (hall_a a)
        exact ⟨⟨v, Finset.mem_coe.mp (hSf ▸ hvS)⟩, hvF⟩
      choose φ hφ using hex_s
      have hφ_inj : Function.Injective φ := fun a₁ a₂ heq ↦ by
        by_contra hne
        exact Set.disjoint_left.mp (hF hne) (hφ a₁) ((congrArg Subtype.val heq) ▸ hφ a₂)
      have hle := Fintype.card_le_of_injective φ hφ_inj
      simp only [Fintype.card_fin, Fintype.card_coe] at hle; omega
    obtain ⟨i, hiS⟩ := hpigeon (fun i ↦ (R_tail i).toSubgraph.verts) hR_tail_disj hSf_lt
    obtain ⟨j, hjS⟩ := hpigeon (fun j ↦ (Q j).toSubgraph.verts) hQ_disj (by omega)
    obtain ⟨k, hkS⟩ := hpigeon (fun k ↦ (P_ijk i j k).toSubgraph.verts) (hP_ijk_disj i j) hSf_lt
    let p := P_ijk i j k
    rcases hP_ijk_ab i j k with ⟨p', hp'_eq, hp'_s, hp'_e, _⟩
    have hp_s_mem : p.startVertex ∈ (R_tail i).toSubgraph.verts := by
      rw [paramDipath_startVertex_eq_of_toSubgraph_eq hp'_eq.symm]; exact hp'_s
    rcases hp_s_mem with ⟨d_s, hd_s⟩
    have hd_s' : s.r i (s.a i + d_s) = p.startVertex := by
      simpa [Nat.add_comm] using (hd_s : s.r i (d_s + s.a i) = p.startVertex)
    have hd_lt_h : s.a i + d_s ≤ h_idx i := by
      refine le_of_lt (hh_gt i (s.a i + d_s) ?_)
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩⟩
      rw [hd_s']; exact ⟨0, rfl⟩
    have hp_e_mem : p.endVertex ∈ (Q j).toSubgraph.verts := by
      rw [paramDipath_endVertex_eq_of_toSubgraph_eq hp'_eq.symm]; exact hp'_e
    rcases hp_e_mem with ⟨t_e, ht_e⟩
    have ht_lt_y : t_e ≤ y_idx j := by
      refine le_of_lt (hy_gt j t_e (Set.mem_union_left _ ?_))
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩⟩
      rw [ht_e]; exact ⟨Fin.last p.len, rfl⟩
    let D'_avoid : Subgraph D'.spanningCoe := D'.spanningCoe.induceSubgraph Sᶜ
    have hseg_le : seg_R i ≤ D' := le_trans (le_iSup seg_R i) (le_trans le_sup_left le_sup_left)
    have hp_le : p.toSubgraph ≤ D' :=
      le_trans (le_trans (le_iSup (fun k' ↦ (P_ijk i j k').toSubgraph) k)
        (le_trans (le_iSup (fun j' ↦ ⨆ k', (P_ijk i j' k').toSubgraph) j)
          (le_iSup (fun i' ↦ ⨆ j', ⨆ k', (P_ijk i' j' k').toSubgraph) i)))
        (le_trans le_sup_right le_sup_left)
    have hinit_le : init_Q j ≤ D' := le_trans (le_iSup init_Q j) le_sup_right
    have hwalk1 : ReflTransGen D'_avoid.Adj (s.r i (s.a i)) p.startVertex := by
      rw [← hd_s']
      refine reflTransGen_mono_rel (fun u v hadj ↦ ?_)
        (paramRay_segment_reflTransGen (s.r i) (Nat.le_add_right (s.a i) d_s))
      simp only [subgraph_segment_eq, Subgraph.adj_inf, induceSubgraph_adj,
        mem_ofPred_eq] at hadj
      have hu_R : u ∈ (R_tail i).toSubgraph.verts := by
        rw [hR_tail_eq]; exact ⟨hadj.2.1.1, hadj.2.1.1, hadj.2.1.2.1⟩
      have hv_R : v ∈ (R_tail i).toSubgraph.verts := by
        rw [hR_tail_eq]; exact ⟨hadj.2.2.1.1, hadj.2.2.1.1, hadj.2.2.1.2.1⟩
      have hadj_seg : (seg_R i).Adj u v := by
        simp only [seg_R, subgraph_segment_eq, Subgraph.adj_inf, induceSubgraph_adj,
          mem_ofPred_eq]
        have h_end : ReflTransGen (s.r i).toSubgraph.Adj
            (s.r i (s.a i + d_s)) (s.r i (h_idx i)) :=
          (paramRay_reflTransGen_iff (s.r i) (s.a i + d_s) (h_idx i)).mpr hd_lt_h
        exact ⟨hadj.1, ⟨hadj.2.1.1, hadj.2.1.2.1, hadj.2.1.2.2.trans h_end⟩,
          ⟨hadj.2.2.1.1, hadj.2.2.1.2.1, hadj.2.2.1.2.2.trans h_end⟩, hadj.2.2.2⟩
      exact ⟨Set.disjoint_left.mp hiS hu_R, Set.disjoint_left.mp hiS hv_R, hseg_le.2 hadj_seg⟩
    have hwalk2 : ReflTransGen D'_avoid.Adj p.startVertex p.endVertex :=
      reflTransGen_mono_rel (fun _ _ hadj ↦
        ⟨Set.disjoint_left.mp hkS (p.toSubgraph.adj_verts hadj).1,
         Set.disjoint_left.mp hkS (p.toSubgraph.adj_verts hadj).2, hp_le.2 hadj⟩)
        (paramDipath_reflTransGen p)
    have hwalk3 : ReflTransGen D'_avoid.Adj p.endVertex (Q j (y_idx j)) := by
      rw [← ht_e]
      refine reflTransGen_mono_rel (fun u v hadj ↦ ?_) (paramRay_segment_reflTransGen (Q j) ht_lt_y)
      simp only [subgraph_segment_eq, Subgraph.adj_inf, induceSubgraph_adj,
        mem_ofPred_eq] at hadj
      have hadj_init : (init_Q j).Adj u v := by
        simp only [init_Q, subgraph_rayInit_eq, Subgraph.adj_inf, induceSubgraph_adj,
          mem_ofPred_eq]
        exact ⟨hadj.1, ⟨hadj.2.1.1, hadj.2.1.2.2⟩, ⟨hadj.2.2.1.1, hadj.2.2.1.2.2⟩, hadj.2.2.2⟩
      exact ⟨Set.disjoint_left.mp hjS hadj.2.1.1, Set.disjoint_left.mp hjS hadj.2.2.1.1,
        hinit_le.2 hadj_init⟩
    have hreach_avoid : TauCeti.ReachableAvoiding D'.spanningCoe.AdjHom S
        (s.r i (s.a i)) (Q j (y_idx j)) := by
      have ha_notS : s.r i (s.a i) ∉ S :=
        Set.disjoint_left.mp hiS
          (by rw [hR_tail_eq]; exact ⟨⟨s.a i, rfl⟩, ⟨s.a i, rfl⟩, Relation.ReflTransGen.refl⟩)
      have hw := (hwalk1.trans hwalk2).trans hwalk3
      generalize hx_eq : s.r i (s.a i) = x_s, hy_eq : Q j (y_idx j) = y_e at hw
      clear hy_eq
      induction hw with
      | refl => exact TauCeti.ReachableAvoiding.refl (hx_eq ▸ ha_notS)
      | tail _ hadj ih => exact ih.tail ⟨hadj.2.2⟩ hadj.2.1
    exact (separatesVertices_iff_not_reachableAvoiding D'.spanningCoe Xn Y S).mp
      hsep (s.r i (s.a i)) ⟨i, rfl⟩ (Q j (y_idx j)) ⟨j, rfl⟩ hreach_avoid
  -- Step 5: Apply Menger to D' and reindex dipaths and Q's
  obtain ⟨P_menger, hP_menger_ab, hP_menger_disj⟩ :=
    (exists_disjoint_abDipaths_iff_forall_le_encard_separator
      D'.spanningCoe Xn Y (m + 1)).mpr hD'_menger
  choose pm hpm_eq hpm_s hpm_e _ using hP_menger_ab
  let lift_pm : Fin (m + 1) → ParamDipath D := fun α ↦
    { len := (pm α).len, toFun := (pm α).toFun, injective' := (pm α).injective',
      adj' := fun idx ↦ D'.adj_sub ((pm α).adj' idx) }
  have hlift_verts : ∀ α, (lift_pm α).toSubgraph.verts ⊆ D'.verts := by
    rintro α _ ⟨idx, rfl⟩
    dsimp only [lift_pm] at idx ⊢
    by_cases h0 : idx = 0
    · subst h0; rcases hpm_s α with ⟨i, hi⟩
      change (pm α).startVertex ∈ D'.verts; rw [← hi]
      exact (le_trans (le_iSup seg_R i) (le_trans le_sup_left le_sup_left)).1
        (by rw [paramRay_segment_verts]; exact ⟨s.a i, le_rfl, hh_ge i, rfl⟩)
    · have hpos : 0 < idx.1 := Fin.pos_of_ne_zero h0
      obtain ⟨j, hj⟩ : ∃ j : Fin (pm α).len, j.succ = idx :=
        ⟨⟨idx.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [← hj]; exact (D'.adj_verts ((pm α).adj' j)).2
  choose start_i hstart_i using fun α : Fin (m + 1) ↦ (hpm_s α : ∃ i, s.r i (s.a i) = _)
  have hstart_inj : Function.Injective start_i := fun α₁ α₂ heq ↦ by
    by_contra hne
    have hsame : (lift_pm α₁).startVertex = (lift_pm α₂).startVertex := by
      dsimp only [lift_pm, paramDipath_startVertex_eq] at *
      rw [← hstart_i α₁, ← hstart_i α₂, heq]
    have hv1 : (lift_pm α₁).startVertex ∈ (P_menger α₁).verts := by rw [← hpm_eq α₁]; exact ⟨0, rfl⟩
    have hv2 : (lift_pm α₂).startVertex ∈ (P_menger α₂).verts := by rw [← hpm_eq α₂]; exact ⟨0, rfl⟩
    exact Set.disjoint_left.mp (hP_menger_disj hne) hv1 (hsame ▸ hv2)
  let σ_start : Fin (m + 1) ≃ Fin (m + 1) :=
    Equiv.ofBijective start_i (Finite.injective_iff_bijective.mp hstart_inj)
  let p_path : Fin (m + 1) → ParamDipath D := fun i ↦ lift_pm (σ_start.symm i)
  have hp_path_start : ∀ i : Fin (m + 1), (p_path i).startVertex = s.r i (s.a i) := fun i ↦ by
    calc (p_path i).startVertex = s.r (start_i (σ_start.symm i)) (s.a (start_i (σ_start.symm i))) :=
          (hstart_i (σ_start.symm i)).symm
      _ = s.r (σ_start (σ_start.symm i)) (s.a (σ_start (σ_start.symm i))) := rfl
      _ = s.r i (s.a i) := by rw [Equiv.apply_symm_apply]
  have hp_path_disj : Pairwise fun i₁ i₂ : Fin (m + 1) ↦
      ((p_path i₁).toSubgraph).VertexDisjoint ((p_path i₂).toSubgraph) := fun i₁ i₂ hne ↦ by
    dsimp only; rw [Subgraph.vertexDisjoint_def,
      show (p_path i₁).toSubgraph.verts = (P_menger (σ_start.symm i₁)).verts by
        rw [← hpm_eq]; rfl,
      show (p_path i₂).toSubgraph.verts = (P_menger (σ_start.symm i₂)).verts by
        rw [← hpm_eq]; rfl]
    exact hP_menger_disj (σ_start.symm.injective.ne hne)
  choose end_j hend_j using fun i : Fin (m + 1) ↦ (hpm_e (σ_start.symm i) : ∃ j, Q j (y_idx j) = _)
  have hend_inj : Function.Injective end_j := fun i₁ i₂ heq ↦ by
    by_contra hne
    have hsame : (p_path i₁).endVertex = (p_path i₂).endVertex := by
      dsimp only [p_path, lift_pm, paramDipath_endVertex_eq] at *
      rw [← hend_j i₁, ← hend_j i₂, heq]
    have hv1 : (p_path i₁).endVertex ∈ (p_path i₁).toSubgraph.verts :=
      ⟨Fin.last (p_path i₁).len, rfl⟩
    have hv2 : (p_path i₂).endVertex ∈ (p_path i₂).toSubgraph.verts :=
      ⟨Fin.last (p_path i₂).len, rfl⟩
    exact Set.disjoint_left.mp (hp_path_disj hne) hv1 (hsame ▸ hv2)
  let σ_end : Fin (m + 2) ≃ Fin (m + 2) := extendFinInjToEquiv end_j hend_inj
  have hσ_end_cast : ∀ i : Fin (m + 1), σ_end i.castSucc = end_j i := fun i ↦ by
    simp [σ_end, extendFinInjToEquiv]
  let Q' : Fin (m + 2) → ParamRay D := fun j ↦ Q (σ_end j)
  let y' : Fin (m + 2) → ℕ := fun j ↦ y_idx (σ_end j)
  have hp_path_end : ∀ i : Fin (m + 1), (p_path i).endVertex = Q' i.castSucc (y' i.castSucc) :=
    fun i ↦ by
      dsimp only [p_path, lift_pm, paramDipath_endVertex_eq, Q', y']
      rw [hσ_end_cast i]
      exact (hend_j i).symm
  -- Key intersection properties of D' with X and Q' tails
  have hD'_inter_X : D'.verts ∩ X = Xn := by
    ext v; refine ⟨fun ⟨hvD, hvX⟩ ↦ ?_, fun hvXn ↦ ⟨?_, hXn_sub_X hvXn⟩⟩
    · rw [hD'_verts] at hvD
      rcases hvD with (hv_seg | hv_P) | hv_Q
      · rcases Set.mem_iUnion.mp hv_seg with ⟨i, hvi⟩
        rcases Set.mem_iUnion.mp hvX with ⟨i', hvi'⟩
        have hii' : i = i' := by
          by_contra hne
          exact Set.disjoint_left.mp (s.hr_disj hne)
            ((paramRay_segment_le (s.r i) _ _).1 hvi) ((paramRay_rayInit_le (s.r i') _).1 hvi')
        subst hii'
        have hv_tail : v ∈ ((s.r i).toSubgraph.rayTail (s.r i (s.a i))).verts := by
          rw [← hR_tail_eq]; rw [paramRay_segment_verts] at hvi
          rcases hvi with ⟨t, hat, _, rfl⟩; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hat
          exact ⟨d, by dsimp [R_tail]; ring_nf⟩
        have hmem_sing : v ∈ ({s.r i (s.a i)} : Set V) :=
          (paramRay_rayTail_inter_rayInit (s.r i) (s.a i)) ▸ ⟨hv_tail, hvi'⟩
        rw [mem_singleton_iff] at hmem_sing; subst hmem_sing; exact ⟨i, rfl⟩
      · rcases Set.mem_iUnion.mp hv_P with ⟨i, hv_P⟩
        rcases Set.mem_iUnion.mp hv_P with ⟨j, hv_P⟩
        rcases Set.mem_iUnion.mp hv_P with ⟨k, hvk⟩
        exact if hvXn : v ∈ Xn then hvXn
          else (Set.disjoint_left.mp (hP_ijk_avoid i j k) hvk ⟨hvX, hvXn⟩).elim
      · rcases Set.mem_iUnion.mp hv_Q with ⟨j, hvj⟩
        exact (Set.disjoint_left.mp (hQ_disjX j) ((paramRay_rayInit_le (Q j) _).1 hvj) hvX).elim
    · rcases hvXn with ⟨i, rfl⟩
      exact (le_trans (le_iSup seg_R i) (le_trans le_sup_left le_sup_left)).1
        (by rw [paramRay_segment_verts]; exact ⟨s.a i, le_rfl, hh_ge i, rfl⟩)
  have hD'_inter_Q_tail : ∀ j : Fin (m + 2),
      D'.verts ∩ ((Q j).toSubgraph.rayTail (Q j (y_idx j))).verts = {Q j (y_idx j)} := by
    intro j; ext v
    refine ⟨fun ⟨hvD, hvQt⟩ ↦ ?_, by
      rintro rfl; refine ⟨(le_trans (le_iSup init_Q j) le_sup_right).1 ?_, ?_⟩
      · rw [paramRay_rayInit_verts]; exact ⟨y_idx j, le_rfl, rfl⟩
      · rw [ParamRay.rayTail_eq]; exact ⟨0, by simp⟩⟩
    rw [ParamRay.rayTail_eq] at hvQt; rcases hvQt with ⟨d, rfl⟩; rw [hD'_verts] at hvD
    rcases hvD with (hv_seg | hv_P) | hv_Q
    · have := hy_gt j (d + y_idx j) (.inr hv_seg); omega
    · have := hy_gt j (d + y_idx j) (.inl hv_P); omega
    · rcases Set.mem_iUnion.mp hv_Q with ⟨j', hvj'⟩
      have hjj' : j = j' := by
        by_contra hne
        exact Set.disjoint_left.mp (hQ_disj hne) ⟨d + y_idx j, rfl⟩
          ((paramRay_rayInit_le (Q j') _).1 hvj')
      subst hjj'
      exact (paramRay_rayTail_inter_rayInit (Q j) (y_idx j)) ▸
        ⟨by rw [ParamRay.rayTail_eq]; exact ⟨d, rfl⟩, hvj'⟩
  -- Step 6: Concatenate to form R^{n+1}_1, ..., R^{n+1}_n and tail R^{n+1}_{n+1}
  have hdisj_rp : ∀ i : Fin (m + 1),
      (X_seg i).verts ∩ (p_path i).toSubgraph.verts = {s.r i (s.a i)} := by
    intro i; ext v
    refine ⟨fun ⟨hvX, hvp⟩ ↦ ?_, by
      rintro rfl; exact ⟨by rw [paramRay_rayInit_verts]; exact ⟨s.a i, le_rfl, rfl⟩,
        by rw [← hp_path_start i]; exact ⟨0, rfl⟩⟩⟩
    have hvXn : v ∈ Xn := by
      rw [← hD'_inter_X]; exact ⟨hlift_verts (σ_start.symm i) hvp, Set.mem_iUnion.mpr ⟨i, hvX⟩⟩
    rcases hvXn with ⟨i', rfl⟩
    have hii' : i = i' := by
      by_contra hne
      exact Set.disjoint_left.mp (s.hr_disj hne) ((paramRay_rayInit_le (s.r i) _).1 hvX)
        ⟨s.a i', rfl⟩
    subst hii'; rfl
  have hdisj_pq : ∀ i : Fin (m + 1),
      (p_path i).toSubgraph.verts ∩
        ((Q' i.castSucc).toSubgraph.rayTail (Q' i.castSucc (y' i.castSucc))).verts =
      {Q' i.castSucc (y' i.castSucc)} := by
    intro i; ext v
    refine ⟨fun ⟨hvp, hvQ⟩ ↦ ?_, by
      rintro rfl; exact ⟨by rw [← hp_path_end i]; exact ⟨Fin.last (p_path i).len, rfl⟩,
        by rw [ParamRay.rayTail_eq]; exact ⟨0, by simp⟩⟩⟩
    have hmem : v ∈ D'.verts ∩ ((Q (σ_end i.castSucc)).toSubgraph.rayTail
        (Q (σ_end i.castSucc) (y_idx (σ_end i.castSucc)))).verts :=
      ⟨hlift_verts (σ_start.symm i) hvp, hvQ⟩
    rwa [hD'_inter_Q_tail (σ_end i.castSucc)] at hmem
  have hdisj_rq : ∀ i : Fin (m + 1),
      Disjoint (X_seg i).verts
        ((Q' i.castSucc).toSubgraph.rayTail (Q' i.castSucc (y' i.castSucc))).verts := fun i ↦
    (hQ_disjX (σ_end i.castSucc)).symm.mono (Set.subset_iUnion (fun i' ↦ (X_seg i').verts) i)
      ((Q' i.castSucc).toSubgraph.rayTail_le _).1
  let r_ext : Fin (m + 1) → ParamRay D := fun i ↦
    concatParamRay (s.r i) (s.a i) (p_path i) (Q' i.castSucc) (y' i.castSucc)
      (hp_path_start i) (hp_path_end i) (hdisj_rp i) (hdisj_pq i) (hdisj_rq i)
  let q_last := Q' (Fin.last (m + 1))
  obtain ⟨k_last, _, hk_last⟩ := exists_paramRay_index_gt_finite q_last D'.verts hD'_fin 0
  let r_last : ParamRay D :=
    { toFun := fun n ↦ q_last (n + k_last),
      injective' := fun _ _ h ↦ Nat.add_right_cancel (q_last.injective' h),
      adj' := fun n ↦ by simpa [Nat.add_right_comm] using q_last.adj' (n + k_last) }
  have hr_last_eq : r_last.toSubgraph = q_last.toSubgraph.rayTail (q_last k_last) :=
    (ParamRay.rayTail_eq q_last k_last).symm
  have hr_last_mem : r_last.toSubgraph ∈ ω.rays := by
    rw [hr_last_eq]; exact rayTail_mem_rays (hQ_mem _) k_last
  have hr_last_disj_D' : Disjoint r_last.toSubgraph.verts D'.verts := by
    rw [Set.disjoint_left]; rintro _ ⟨n, rfl⟩ hvD; have := hk_last (n + k_last) hvD; omega
  let r_next : Fin (m + 2) → ParamRay D := Fin.lastCases r_last r_ext
  have hr_next_last : r_next (Fin.last (m + 1)) = r_last := Fin.lastCases_last
  have hr_next_cast : ∀ i : Fin (m + 1), r_next i.castSucc = r_ext i := Fin.lastCases_castSucc
  have hr_ext_mem : ∀ i : Fin (m + 1), (r_ext i).toSubgraph ∈ ω.rays := fun i ↦ by
    have htail_eq := concatParamRay_rayTail_eq (s.r i) (s.a i) (p_path i)
      (Q' i.castSucc) (y' i.castSucc) (hp_path_start i) (hp_path_end i)
      (hdisj_rp i) (hdisj_pq i) (hdisj_rq i)
    have htail_mem := rayTail_mem_rays (hQ_mem (σ_end i.castSucc)) (y' i.castSucc + 1)
    rw [← htail_eq] at htail_mem
    exact mem_rays_of_rayEquiv htail_mem (r_ext i).isRay_toSubgraph
      (Quotient.exact (End.rayTail_mk (r_ext i).isRay_toSubgraph
        ⟨s.a i + (p_path i).len + 1, rfl⟩))
  have hr_next_mem : ∀ j : Fin (m + 2), (r_next j).toSubgraph ∈ ω.rays := fun j ↦ by
    cases j using Fin.lastCases with
    | last => rw [hr_next_last]; exact hr_last_mem
    | cast i => rw [hr_next_cast]; exact hr_ext_mem i
  have hr_next_disj : Pairwise fun j₁ j₂ : Fin (m + 2) ↦
      ((r_next j₁).toSubgraph).VertexDisjoint ((r_next j₂).toSubgraph) := by
    have hX_P_disj : ∀ {i₁ i₂ : Fin (m + 1)}, i₁ ≠ i₂ →
        Disjoint (X_seg i₁).verts (p_path i₂).toSubgraph.verts := by
      intro i₁ i₂ hne; rw [Set.disjoint_left]; intro v hvX hvP
      have hvXn : v ∈ Xn := by
        rw [← hD'_inter_X]; exact ⟨hlift_verts (σ_start.symm i₂) hvP, Set.mem_iUnion.mpr ⟨i₁, hvX⟩⟩
      rcases hvXn with ⟨i', rfl⟩
      have hii' : i₁ = i' := by
        by_contra hne'
        exact Set.disjoint_left.mp (s.hr_disj hne') ((paramRay_rayInit_le (s.r i₁) _).1 hvX)
          ⟨s.a i', rfl⟩
      subst hii'
      exact Set.disjoint_left.mp (hp_path_disj hne)
        (by dsimp only; rw [← hp_path_start i₁]; exact ⟨0, rfl⟩) hvP
    have hP_Q_disj : ∀ {i₁ i₂ : Fin (m + 1)}, i₁ ≠ i₂ →
        Disjoint (p_path i₁).toSubgraph.verts
          ((Q' i₂.castSucc).toSubgraph.rayTail (Q' i₂.castSucc (y' i₂.castSucc))).verts := by
      intro i₁ i₂ hne; rw [Set.disjoint_left]; intro v hvP hvQ
      have hmem : v ∈ D'.verts ∩ ((Q (σ_end i₂.castSucc)).toSubgraph.rayTail
          (Q (σ_end i₂.castSucc) (y_idx (σ_end i₂.castSucc)))).verts :=
        ⟨hlift_verts (σ_start.symm i₁) hvP, hvQ⟩
      rw [hD'_inter_Q_tail (σ_end i₂.castSucc), mem_singleton_iff] at hmem
      exact Set.disjoint_left.mp (hp_path_disj hne) hvP
        (by rw [hmem, ← hp_path_end i₂]; exact ⟨Fin.last (p_path i₂).len, rfl⟩)
    have hext_disj : Pairwise fun i₁ i₂ : Fin (m + 1) ↦
        ((r_ext i₁).toSubgraph).VertexDisjoint ((r_ext i₂).toSubgraph) := by
      intro i₁ i₂ hne
      rw [Subgraph.vertexDisjoint_def, concatParamRay_verts, concatParamRay_verts,
        Set.disjoint_left]
      intro v hv₁ hv₂
      have hQ_ne : σ_end i₁.castSucc ≠ σ_end i₂.castSucc :=
        σ_end.injective.ne ((Fin.castSucc_injective (m + 1)).ne hne)
      rcases hv₁ with ((hvX₁ | hvP₁) | hvQ₁) <;> rcases hv₂ with ((hvX₂ | hvP₂) | hvQ₂)
      · exact Set.disjoint_left.mp ((s.hr_disj hne).mono ((paramRay_rayInit_le (s.r i₁) _).1)
          ((paramRay_rayInit_le (s.r i₂) _).1)) hvX₁ hvX₂
      · exact Set.disjoint_left.mp (hX_P_disj hne) hvX₁ hvP₂
      · exact Set.disjoint_left.mp (hQ_disjX (σ_end i₂.castSucc))
          (((Q' i₂.castSucc).toSubgraph.rayTail_le _).1 hvQ₂) (Set.mem_iUnion.mpr ⟨i₁, hvX₁⟩)
      · exact Set.disjoint_left.mp (hX_P_disj hne.symm) hvX₂ hvP₁
      · exact Set.disjoint_left.mp (hp_path_disj hne) hvP₁ hvP₂
      · exact Set.disjoint_left.mp (hP_Q_disj hne) hvP₁ hvQ₂
      · exact Set.disjoint_left.mp (hQ_disjX (σ_end i₁.castSucc))
          (((Q' i₁.castSucc).toSubgraph.rayTail_le _).1 hvQ₁) (Set.mem_iUnion.mpr ⟨i₂, hvX₂⟩)
      · exact Set.disjoint_left.mp (hP_Q_disj hne.symm) hvP₂ hvQ₁
      · exact Set.disjoint_left.mp ((hQ_disj hQ_ne).mono
          (((Q' i₁.castSucc).toSubgraph.rayTail_le _).1)
          (((Q' i₂.castSucc).toSubgraph.rayTail_le _).1)) hvQ₁ hvQ₂
    have hlast_ext : ∀ i : Fin (m + 1),
        (r_last.toSubgraph).VertexDisjoint ((r_ext i).toSubgraph) := by
      intro i; rw [Subgraph.vertexDisjoint_def, concatParamRay_verts, Set.disjoint_left]
      intro v hv_last hv_ext
      have hQ_ne : σ_end (Fin.last (m + 1)) ≠ σ_end i.castSucc :=
        σ_end.injective.ne (Fin.ne_of_val_ne (by have := i.2; simp; omega))
      rcases hv_ext with (hvX | hvP) | hvQ
      · exact Set.disjoint_left.mp (hQ_disjX (σ_end (Fin.last (m + 1))))
          ((hr_last_eq ▸ (q_last.toSubgraph.rayTail_le _).1) hv_last)
          (Set.mem_iUnion.mpr ⟨i, hvX⟩)
      · exact Set.disjoint_left.mp hr_last_disj_D' hv_last (hlift_verts (σ_start.symm i) hvP)
      · exact Set.disjoint_left.mp ((hQ_disj hQ_ne).mono
          ((hr_last_eq ▸ (q_last.toSubgraph.rayTail_le _).1))
          (((Q' i.castSucc).toSubgraph.rayTail_le _).1)) hv_last hvQ
    intro j₁ j₂ hne
    cases j₁ using Fin.lastCases with
    | last => cases j₂ using Fin.lastCases with
      | last => exact (hne rfl).elim
      | cast i₂ => rw [hr_next_last, hr_next_cast]; exact hlast_ext i₂
    | cast i₁ => cases j₂ using Fin.lastCases with
      | last => rw [hr_next_last, hr_next_cast]; exact (hlast_ext i₁).symm
      | cast i₂ =>
        rw [hr_next_cast, hr_next_cast]; exact hext_disj fun h ↦ hne (congrArg Fin.castSucc h)
  -- Step 7: Construct 𝒫^{n+1} and X^{n+1}
  have hex_next_cast : ∀ i : Fin (m + 1), ∃ d : ParamDipath D × ParamDipath D × ℕ,
      s.a i < d.2.2 ∧ Disjoint d.1.toSubgraph.verts s.P_history ∧
      Disjoint d.2.1.toSubgraph.verts s.P_history ∧
      d.1.toSubgraph.IsABDipath R₀.verts ((r_ext i).toSubgraph.rayInit (r_ext i d.2.2)).verts ∧
      d.2.1.toSubgraph.IsABDipath
        ((r_ext i).toSubgraph.rayInit (r_ext i d.2.2)).verts R₀.verts := by
    intro i
    obtain ⟨p_to, hp_to_ab, hp_to_disj⟩ :=
      exists_abDipath_disjoint (end_rays_dominate hR₀ (hr_ext_mem i)) s.hP_hist_fin
    obtain ⟨p_from, hp_from_ab, hp_from_disj⟩ :=
      exists_abDipath_disjoint (end_rays_dominate (hr_ext_mem i) hR₀) s.hP_hist_fin
    obtain ⟨a_new, ha_gt, ha_bound⟩ := exists_paramRay_index_gt_finite (r_ext i) _
      ((hp_to_ab.isDipath.verts_finite).union (hp_from_ab.isDipath.verts_finite)) (s.a i)
    obtain ⟨h1, h2⟩ := rayInit_restrict_pair (r_ext i) a_new hp_to_ab hp_from_ab ha_bound
    exact ⟨(p_to, p_from, a_new), ha_gt, hp_to_disj, hp_from_disj, h1, h2⟩
  choose d_cast hd_cast_a hd_cast_disj_to hd_cast_disj_from hd_cast_to hd_cast_from
    using hex_next_cast
  obtain ⟨p_to_last, hp_to_last_ab, _⟩ :=
    exists_abDipath_disjoint (end_rays_dominate hR₀ hr_last_mem) s.hP_hist_fin
  obtain ⟨p_from_last, hp_from_last_ab, _⟩ :=
    exists_abDipath_disjoint (end_rays_dominate hr_last_mem hR₀) s.hP_hist_fin
  have hU_last_fin : (p_to_last.toSubgraph.verts ∪ p_from_last.toSubgraph.verts).Finite :=
    (hp_to_last_ab.isDipath.verts_finite).union (hp_from_last_ab.isDipath.verts_finite)
  obtain ⟨a_last, _, ha_last_bound⟩ := exists_paramRay_index_gt_finite r_last _ hU_last_fin 0
  obtain ⟨hp_to_last_init, hp_from_last_init⟩ :=
    rayInit_restrict_pair r_last a_last hp_to_last_ab hp_from_last_ab ha_last_bound
  let a_next : Fin (m + 2) → ℕ := Fin.lastCases a_last (fun i ↦ (d_cast i).2.2)
  let P_to_next : Fin (m + 2) → ParamDipath D := Fin.lastCases p_to_last (fun i ↦ (d_cast i).1)
  let P_from_next : Fin (m + 2) → ParamDipath D :=
    Fin.lastCases p_from_last (fun i ↦ (d_cast i).2.1)
  let P_hist_next : Set V := s.P_history ∪
    ⋃ j : Fin (m + 2), ((P_to_next j).toSubgraph.verts ∪ (P_from_next j).toSubgraph.verts)
  have hfin_j : ∀ j : Fin (m + 2),
      ((P_to_next j).toSubgraph.verts ∪ (P_from_next j).toSubgraph.verts).Finite := fun j ↦ by
    cases j using Fin.lastCases with
    | last => simp only [P_to_next, P_from_next, Fin.lastCases_last]; exact hU_last_fin
    | cast i =>
      simp only [P_to_next, P_from_next, Fin.lastCases_castSucc]
      exact (hd_cast_to i).isDipath.verts_finite.union (hd_cast_from i).isDipath.verts_finite
  refine ⟨
    { r := r_next, a := a_next, P_to := P_to_next, P_from := P_from_next, P_history := P_hist_next,
      hr_mem := hr_next_mem, hr_disj := hr_next_disj,
      hP_to := fun j ↦ by
        cases j using Fin.lastCases with
        | last => simp only [r_next, a_next, P_to_next, Fin.lastCases_last]; exact hp_to_last_init
        | cast i =>
          simp only [r_next, a_next, P_to_next, Fin.lastCases_castSucc]; exact hd_cast_to i,
      hP_from := fun j ↦ by
        cases j using Fin.lastCases with
        | last =>
          simp only [r_next, a_next, P_from_next, Fin.lastCases_last]; exact hp_from_last_init
        | cast i =>
          simp only [r_next, a_next, P_from_next, Fin.lastCases_castSucc]; exact hd_cast_from i,
      hP_sub := fun j ↦
        ⟨fun v hv ↦ Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨j, Set.mem_union_left _ hv⟩),
         fun v hv ↦ Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨j, Set.mem_union_right _ hv⟩)⟩,
      hP_hist_fin := s.hP_hist_fin.union (Set.finite_iUnion hfin_j) },
    fun i ↦ by simp only [a_next, Fin.lastCases_castSucc]; exact hd_cast_a i,
    fun i t ht ↦ by
      dsimp only; rw [hr_next_cast]; exact concatParamRay_apply_le _ _ _ _ _ _ _ _ _ _ ht,
    fun i ↦ by
      simp only [P_to_next, P_from_next, Fin.lastCases_castSucc]
      exact ⟨hd_cast_disj_to i, hd_cast_disj_from i⟩,
    Set.subset_union_left⟩

/-- **Theorem `\label{thm:endDeg}` `\ref{itm:endDeg1}` (countable family)**: If an end `ω` of a
digraph `D` contains `n` pairwise vertex-disjoint rays for every `n : ℕ`, then `ω` contains a
countably infinite family `R : ℕ → Subgraph D` of pairwise vertex-disjoint rays. -/
theorem endDeg_rays_countable {V : Type*} {D : Digraph V} {ω : D.End}
    (h : ∀ n : ℕ, ∃ R : Fin n → Subgraph D,
      (∀ i, R i ∈ ω.rays) ∧ Pairwise fun i j ↦ (R i).VertexDisjoint (R j)) :
    ∃ R : ℕ → Subgraph D,
      (∀ n, R n ∈ ω.rays) ∧ Pairwise fun i j ↦ (R i).VertexDisjoint (R j) := by
  classical
  obtain ⟨R₁, hR₁_mem, _⟩ := h 1
  let R₀ : Subgraph D := R₁ 0
  have hR₀ : R₀ ∈ ω.rays := hR₁_mem 0
  let stepFn : ∀ m : ℕ, ∀ s : Stage D ω R₀ m,
      {s' : Stage D ω R₀ (m + 1) //
        (∀ i : Fin (m + 1), s.a i < s'.a i.castSucc) ∧
        (∀ i : Fin (m + 1), ∀ t ≤ s.a i, s'.r i.castSucc t = s.r i t) ∧
        (∀ i : Fin (m + 1),
          Disjoint (s'.P_to i.castSucc).toSubgraph.verts s.P_history ∧
          Disjoint (s'.P_from i.castSucc).toSubgraph.verts s.P_history) ∧
        s.P_history ⊆ s'.P_history} :=
    fun _ s ↦
      ⟨Classical.choose (exists_stepStage hR₀ h s),
       Classical.choose_spec (exists_stepStage hR₀ h s)⟩
  let seq : ∀ m : ℕ, Stage D ω R₀ m :=
    Nat.rec (baseStage ω R₀ hR₀) fun m prev ↦ (stepFn m prev).1
  have hseq_a : ∀ m (i : Fin (m + 1)), (seq m).a i < (seq (m + 1)).a i.castSucc :=
    fun m i ↦ (stepFn m (seq m)).2.1 i
  have hseq_r : ∀ m (i : Fin (m + 1)), ∀ t ≤ (seq m).a i,
      (seq (m + 1)).r i.castSucc t = (seq m).r i t :=
    fun m i t ht ↦ (stepFn m (seq m)).2.2.1 i t ht
  have hseq_P_disj : ∀ m (i : Fin (m + 1)),
      Disjoint ((seq (m + 1)).P_to i.castSucc).toSubgraph.verts (seq m).P_history ∧
      Disjoint ((seq (m + 1)).P_from i.castSucc).toSubgraph.verts (seq m).P_history :=
    fun m i ↦ (stepFn m (seq m)).2.2.2.1 i
  have hseq_hist_mono : ∀ m₁ m₂, m₁ ≤ m₂ → (seq m₁).P_history ⊆ (seq m₂).P_history := by
    intro m₁ m₂ hle; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
    induction d with
    | zero => exact Set.Subset.rfl
    | succ d ih => exact Set.Subset.trans ih (stepFn (m₁ + d) (seq (m₁ + d))).2.2.2.2
  let idx (k d : ℕ) : Fin (k + d + 1) := ⟨k, by omega⟩
  have hidx_succ : ∀ k d, (idx k d).castSucc = idx k (d + 1) := fun _ _ ↦ rfl
  let r_seq (k : ℕ) : ℕ → ParamRay D := fun d ↦ (seq (k + d)).r (idx k d)
  let a_seq (k : ℕ) : ℕ → ℕ := fun d ↦ (seq (k + d)).a (idx k d)
  have ha_seq_mono : ∀ k d, a_seq k d < a_seq k (d + 1) :=
    fun k d ↦ by dsimp [a_seq]; rw [← hidx_succ]; exact hseq_a (k + d) (idx k d)
  have hr_seq_coh : ∀ k d, ∀ t ≤ a_seq k d, r_seq k (d + 1) t = r_seq k d t :=
    fun k d t ht ↦ by dsimp [r_seq]; rw [← hidx_succ]; exact hseq_r (k + d) (idx k d) t ht
  let r_lim : ℕ → ParamRay D := fun k ↦
    limitParamRay (r_seq k) (a_seq k) (ha_seq_mono k) (hr_seq_coh k)
  have hdom_of_seq : ∀ (k : ℕ) (A_dir B_dir : Subgraph D),
      (∀ n : ℕ, ∃ p : ParamDipath D,
        p.toSubgraph.IsABDipath A_dir.verts B_dir.verts ∧
        p.toSubgraph.verts ⊆ (seq (k + n + 1)).P_history ∧
        Disjoint p.toSubgraph.verts (seq (k + n)).P_history) →
      RayDominates D A_dir B_dir := by
    intro k A_dir B_dir hex
    rw [rayDominates_iff_forall_fin]; intro N
    choose P_n hP_n_ab hP_n_sub hP_n_disj using fun n : Fin N ↦ hex n.1
    refine ⟨fun n ↦ (P_n n).toSubgraph, hP_n_ab, fun n₁ n₂ hne_n ↦ ?_⟩
    wlog hlt : n₁ < n₂ generalizing n₁ n₂ with H
    · exact (H n₂ n₁ hne_n.symm (lt_of_le_of_ne (not_lt.mp hlt) hne_n.symm)).symm
    dsimp only; rw [Subgraph.vertexDisjoint_def]
    exact (hP_n_disj n₂).symm.mono_left
      ((hP_n_sub n₁).trans (hseq_hist_mono (k + n₁.1 + 1) (k + n₂.1) (by omega)))
  refine ⟨fun k ↦ (r_lim k).toSubgraph, fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_⟩
  · refine mem_rays_of_rayEquiv hR₀ (r_lim k).isRay_toSubgraph ⟨?_, ?_⟩
    · refine hdom_of_seq k R₀ (r_lim k).toSubgraph fun n ↦ ?_
      have hseg_le := limitParamRay_rayInit_le (r_seq k) (a_seq k) (ha_seq_mono k)
        (hr_seq_coh k) (n + 1)
      rcases (seq (k + n + 1)).hP_to (idx k (n + 1)) with ⟨q, hq_eq, hq_s, hq_e, _⟩
      obtain ⟨p, hp_ab, hp_le⟩ := exists_abDipath_of_reflTransGen
        hq_s (⟨0, rfl⟩ : q.startVertex ∈ q.toSubgraph.verts)
        (hseg_le.1 hq_e) (paramDipath_reflTransGen q)
      have hp_le' : p.toSubgraph ≤ ((seq (k + n + 1)).P_to (idx k (n + 1))).toSubgraph :=
        hq_eq ▸ hp_le
      refine ⟨p, hp_ab, hp_le'.1.trans ((seq (k + n + 1)).hP_sub (idx k (n + 1))).1, ?_⟩
      rw [← hidx_succ] at hp_le'; exact (hseq_P_disj (k + n) (idx k n)).1.mono_left hp_le'.1
    · refine hdom_of_seq k (r_lim k).toSubgraph R₀ fun n ↦ ?_
      have hseg_le := limitParamRay_rayInit_le (r_seq k) (a_seq k) (ha_seq_mono k)
        (hr_seq_coh k) (n + 1)
      rcases (seq (k + n + 1)).hP_from (idx k (n + 1)) with ⟨q, hq_eq, hq_s, hq_e, _⟩
      obtain ⟨p, hp_ab, hp_le⟩ := exists_abDipath_of_reflTransGen
        (hseg_le.1 hq_s) (⟨0, rfl⟩ : q.startVertex ∈ q.toSubgraph.verts)
        hq_e (paramDipath_reflTransGen q)
      have hp_le' : p.toSubgraph ≤ ((seq (k + n + 1)).P_from (idx k (n + 1))).toSubgraph :=
        hq_eq ▸ hp_le
      refine ⟨p, hp_ab, hp_le'.1.trans ((seq (k + n + 1)).hP_sub (idx k (n + 1))).2, ?_⟩
      rw [← hidx_succ] at hp_le'; exact (hseq_P_disj (k + n) (idx k n)).2.mono_left hp_le'.1
  · have ha_self : ∀ k d, d ≤ a_seq k d := fun k ↦
      Nat.rec (Nat.zero_le _) fun d ih ↦ Nat.succ_le_of_lt (lt_of_le_of_lt ih (ha_seq_mono k d))
    have h_seq_verts_eq : ∀ {m₁ m₂} (hm : m₁ = m₂) (i₁ : Fin (m₁ + 1)) (i₂ : Fin (m₂ + 1)),
        i₁.1 = i₂.1 → ((seq m₁).r i₁).toSubgraph.verts = ((seq m₂).r i₂).toSubgraph.verts := by
      intro m₁ m₂ hm i₁ i₂ hi; subst hm; cases Fin.ext hi; rfl
    have h_lim_in_seq : ∀ k t m (hkm : k + t ≤ m),
        (r_lim k) t ∈ ((seq m).r ⟨k, by omega⟩).toSubgraph.verts := by
      intro k t m hkm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
      have hcoh_it : ∀ d', r_seq k (t + d') t = r_seq k t t := fun d' ↦ by
        induction d' with
        | zero => rfl
        | succ d' ih =>
          have hstep := hr_seq_coh k (t + d') t ((Nat.le_add_right t d').trans (ha_self k (t + d')))
          simpa [Nat.add_assoc] using hstep.trans ih
      rw [h_seq_verts_eq (show k + t + d = k + (t + d) by omega) ⟨k, by omega⟩ (idx k (t + d)) rfl]
      exact ⟨t, hcoh_it d⟩
    dsimp only; rw [Subgraph.vertexDisjoint_def, Set.disjoint_left]
    rintro _ ⟨t₁, rfl⟩ ⟨t₂, ht₂⟩; let m := max (k₁ + t₁) (k₂ + t₂)
    exact Set.disjoint_left.mp
      ((seq m).hr_disj (fun heq ↦ hne (congrArg Fin.val heq) :
        (⟨k₁, by omega⟩ : Fin (m + 1)) ≠ ⟨k₂, by omega⟩))
      (h_lim_in_seq k₁ t₁ m (le_max_left _ _)) (ht₂ ▸ h_lim_in_seq k₂ t₂ m (le_max_right _ _))

/-- **Theorem `\label{thm:endDeg}` `\ref{itm:endDeg1}`**: If an end `ω` of a digraph `D` contains
`n` pairwise vertex-disjoint rays for every `n : ℕ`, then `ω` contains an infinite family
`ℱ ⊆ ω.rays` of pairwise vertex-disjoint rays. -/
theorem endDeg_rays {V : Type*} {D : Digraph V} {ω : D.End}
    (h : ∀ n : ℕ, ∃ R : Fin n → Subgraph D,
      (∀ i, R i ∈ ω.rays) ∧ Pairwise fun i j ↦ (R i).VertexDisjoint (R j)) :
    ∃ ℱ : Set (Subgraph D),
      ℱ ⊆ ω.rays ∧ ℱ.Infinite ∧ ℱ.Pairwise Subgraph.VertexDisjoint := by
  obtain ⟨R, hR_mem, hR_disj⟩ := endDeg_rays_countable h
  have hR_inj : Function.Injective R := fun i j hij ↦ by
    by_contra hne; obtain ⟨v, hv⟩ := (hR_mem i).1.1.1
    exact Set.disjoint_left.mp (hR_disj hne) hv (hij ▸ hv)
  refine ⟨Set.range R, ?_, Set.infinite_range_of_injective hR_inj, ?_⟩
  · rintro _ ⟨n, rfl⟩; exact hR_mem n
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne; exact hR_disj fun hij ↦ hne (congrArg R hij)

end EndDegreeRays

section EndDegreeAntiRaysAndAttainment
variable {V : Type*} {D : Digraph V}

lemma mem_antiRays_iff_reverse_mem_rays (ω : D.End) (Q : Subgraph D) :
    Q ∈ ω.antiRays ↔ Q.reverse ∈ (OrderDual.ofDual (Digraph.End.reverseOrderIso D ω)).rays := by
  simp only [end_antiRays_eq, end_rays_eq, Subgraph.isRay_reverse_iff, mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨h, rfl⟩; exact ⟨h.symm, rfl⟩
  · rintro ⟨h, hmk⟩
    refine ⟨h.symm, ?_⟩
    have h_iso := congrArg (fun x ↦ (Digraph.End.reverseOrderIso D).symm (OrderDual.toDual x)) hmk
    simp only [OrderDual.toDual_ofDual] at h_iso
    have h_left : (Digraph.End.reverseOrderIso D).symm
        (OrderDual.toDual (End.mk Q.reverse h)) = End.mk Q h.symm :=
      Quotient.sound ((raySetoid D).refl ⟨Q, h.symm⟩)
    exact h_left.symm.trans (h_iso.trans ((Digraph.End.reverseOrderIso D).symm_apply_apply ω))

/-- **Theorem `\label{thm:endDeg}` `\ref{itm:endDeg2}` (countable family)**: If an end `ω` of a
digraph `D` contains `n` pairwise vertex-disjoint anti-rays for every `n : ℕ`, then `ω` contains a
countably infinite family `Q : ℕ → Subgraph D` of pairwise vertex-disjoint anti-rays. -/
theorem endDeg_antiRays_countable {V : Type*} {D : Digraph V} {ω : D.End}
    (h : ∀ n : ℕ, ∃ Q : Fin n → Subgraph D,
      (∀ i, Q i ∈ ω.antiRays) ∧ Pairwise fun i j ↦ (Q i).VertexDisjoint (Q j)) :
    ∃ Q : ℕ → Subgraph D,
      (∀ n, Q n ∈ ω.antiRays) ∧ Pairwise fun i j ↦ (Q i).VertexDisjoint (Q j) := by
  let ω' : D.reverse.End := OrderDual.ofDual (Digraph.End.reverseOrderIso D ω)
  obtain ⟨R, hR_mem, hR_disj⟩ := endDeg_rays_countable (ω := ω') fun n ↦ by
    obtain ⟨Q, hQ_mem, hQ_disj⟩ := h n
    exact ⟨fun i ↦ (Q i).reverse, fun i ↦ (mem_antiRays_iff_reverse_mem_rays ω (Q i)).mp (hQ_mem i),
      fun i j hne ↦ hQ_disj hne⟩
  exact ⟨fun n ↦ (R n).reverse,
    fun n ↦ (mem_antiRays_iff_reverse_mem_rays ω (R n).reverse).mpr (hR_mem n),
    fun i j hne ↦ hR_disj hne⟩

/-- **Theorem `\label{thm:endDeg}` `\ref{itm:endDeg2}`**: If an end `ω` of a digraph `D` contains
`n` pairwise vertex-disjoint anti-rays for every `n : ℕ`, then `ω` contains an infinite family
`ℱ ⊆ ω.antiRays` of pairwise vertex-disjoint anti-rays. -/
theorem endDeg_antiRays {V : Type*} {D : Digraph V} {ω : D.End}
    (h : ∀ n : ℕ, ∃ Q : Fin n → Subgraph D,
      (∀ i, Q i ∈ ω.antiRays) ∧ Pairwise fun i j ↦ (Q i).VertexDisjoint (Q j)) :
    ∃ ℱ : Set (Subgraph D),
      ℱ ⊆ ω.antiRays ∧ ℱ.Infinite ∧ ℱ.Pairwise Subgraph.VertexDisjoint := by
  obtain ⟨Q, hQ_mem, hQ_disj⟩ := endDeg_antiRays_countable h
  have hQ_inj : Function.Injective Q := fun i j hij ↦ by
    by_contra hne; obtain ⟨v, hv⟩ := (hQ_mem i).1.1.1
    exact Set.disjoint_left.mp (hQ_disj hne) hv (hij ▸ hv)
  refine ⟨Set.range Q, ?_, Set.infinite_range_of_injective hQ_inj, ?_⟩
  · rintro _ ⟨n, rfl⟩; exact hQ_mem n
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne; exact hQ_disj fun hij ↦ hne (congrArg Q hij)

/-- The supremum defining `ω.inDegree` is always attained by a family of pairwise vertex-disjoint
rays in `ω.rays` (both when `ω.inDegree < ⊤` and when `ω.inDegree = ⊤`). -/
theorem inDegree_attained (D : Digraph V) (ω : D.End) :
    ∃ ℱ : Set (Subgraph D),
      ℱ ⊆ ω.rays ∧ ℱ.Pairwise Subgraph.VertexDisjoint ∧ ℱ.encard = ω.inDegree := by
  classical
  have hex_fin : ∀ n : ℕ, (n : ℕ∞) ≤ ω.inDegree →
      ∃ R : Fin n → Subgraph D,
        (∀ i, R i ∈ ω.rays) ∧ Pairwise fun i j ↦ (R i).VertexDisjoint (R j) := by
    intro n hle
    cases n with
    | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ m =>
      have hlt : ((m : ℕ) : ℕ∞) < ω.inDegree :=
        lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self m)) hle
      rw [end_inDegree_eq, lt_iSup_iff] at hlt; rcases hlt with ⟨ℱ, hlt⟩
      rw [lt_iSup_iff] at hlt; rcases hlt with ⟨hℱ_sub, hlt⟩
      rw [lt_iSup_iff] at hlt; rcases hlt with ⟨hℱ_disj, hlt_card⟩
      have hge : ((m + 1 : ℕ) : ℕ∞) ≤ ℱ.encard := Order.add_one_le_of_lt hlt_card
      obtain ⟨S, hS_sub, hS_card⟩ := Set.exists_subset_encard_eq hge
      have hS_fin : S.Finite := Set.encard_lt_top_iff.mp (hS_card ▸ ENat.natCast_lt_top (m + 1))
      obtain ⟨Sf, rfl⟩ := hS_fin.exists_finset_coe
      rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at hS_card
      let e := Sf.equivFinOfCardEq hS_card
      refine ⟨fun i ↦ (e.symm i).1,
        fun i ↦ hℱ_sub (hS_sub (Finset.mem_coe.mpr (e.symm i).2)),
        fun i j hne ↦ hℱ_disj (hS_sub (Finset.mem_coe.mpr (e.symm i).2))
          (hS_sub (Finset.mem_coe.mpr (e.symm j).2))
          (fun h ↦ hne (e.symm.injective (Subtype.ext h)))⟩
  by_cases htop : ω.inDegree = ⊤
  · obtain ⟨ℱ, hℱ_sub, hℱ_inf, hℱ_disj⟩ := endDeg_rays fun n ↦ hex_fin n (htop ▸ le_top)
    exact ⟨ℱ, hℱ_sub, hℱ_disj, hℱ_inf.encard_eq.trans htop.symm⟩
  · lift ω.inDegree to ℕ using htop with k hk
    obtain ⟨R, hR_mem, hR_disj⟩ := hex_fin k (by simp [hk])
    have hR_inj : Function.Injective R := fun i j hij ↦ by
      by_contra hne; obtain ⟨v, hv⟩ := (hR_mem i).1.1.1
      exact Set.disjoint_left.mp (hR_disj hne) hv (hij ▸ hv)
    refine ⟨Set.range R, ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact hR_mem i
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne; exact hR_disj fun hij ↦ hne (congrArg R hij)
    · rw [← Set.image_univ, Set.InjOn.encard_image hR_inj.injOn]
      simp [ENat.card_eq_coe_fintype_card, hk]

/-- `ω.inDegree = ⊤` if and only if `ω.rays` contains an infinite pairwise vertex-disjoint
family of rays. -/
theorem inDegree_eq_top_iff (D : Digraph V) (ω : D.End) :
    ω.inDegree = ⊤ ↔
      ∃ ℱ : Set (Subgraph D), ℱ ⊆ ω.rays ∧ ℱ.Infinite ∧ ℱ.Pairwise Subgraph.VertexDisjoint := by
  refine ⟨fun htop ↦ ?_, fun ⟨ℱ, hℱ_sub, hℱ_inf, hℱ_disj⟩ ↦ ?_⟩
  · obtain ⟨ℱ, hℱ_sub, hℱ_disj, hℱ_card⟩ := inDegree_attained D ω
    rw [htop, Set.encard_eq_top_iff] at hℱ_card; exact ⟨ℱ, hℱ_sub, hℱ_card, hℱ_disj⟩
  · have hle : ℱ.encard ≤ ω.inDegree := le_iSup₂_of_le ℱ hℱ_sub (le_iSup_of_le hℱ_disj le_rfl)
    rw [hℱ_inf.encard_eq, top_le_iff] at hle; exact hle

/-- The supremum defining `ω.outDegree` is always attained by a family of pairwise vertex-disjoint
anti-rays in `ω.antiRays` (both when `ω.outDegree < ⊤` and when `ω.outDegree = ⊤`). -/
theorem outDegree_attained (D : Digraph V) (ω : D.End) :
    ∃ ℱ : Set (Subgraph D),
      ℱ ⊆ ω.antiRays ∧ ℱ.Pairwise Subgraph.VertexDisjoint ∧ ℱ.encard = ω.outDegree := by
  let ω' : D.reverse.End := OrderDual.ofDual (Digraph.End.reverseOrderIso D ω)
  have hrev_inj : Function.Injective (Subgraph.reverse : Subgraph D.reverse → Subgraph D) :=
    fun _ _ h ↦ congrArg (fun H : Subgraph D ↦ H.reverse) h
  have hdeg_eq : ω.outDegree = ω'.inDegree := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun ℱ hℱ ↦ iSup_le fun hdisj ↦ ?_
      let ℱ' : Set (Subgraph D.reverse) := Subgraph.reverse '' ℱ
      have hℱ'_sub : ℱ' ⊆ ω'.rays := by
        rintro _ ⟨Q, hQ, rfl⟩; exact (mem_antiRays_iff_reverse_mem_rays ω Q).mp (hℱ hQ)
      have hℱ'_disj : ℱ'.Pairwise Subgraph.VertexDisjoint := by
        rintro _ ⟨Q₁, hQ₁, rfl⟩ _ ⟨Q₂, hQ₂, rfl⟩ hne
        exact hdisj hQ₁ hQ₂ fun h ↦ hne (congrArg Subgraph.reverse h)
      have hrevFn_inj :
          Function.Injective (Subgraph.reverse : Subgraph D → Subgraph D.reverse) :=
        fun _ _ h ↦ congrArg (fun H : Subgraph D.reverse ↦ H.reverse) h
      have hcard : ℱ.encard = ℱ'.encard := (Set.InjOn.encard_image hrevFn_inj.injOn).symm
      rw [hcard]; exact le_iSup₂_of_le ℱ' hℱ'_sub (le_iSup_of_le hℱ'_disj le_rfl)
    · refine iSup₂_le fun ℱ' hℱ' ↦ iSup_le fun hdisj' ↦ ?_
      let ℱ : Set (Subgraph D) := Subgraph.reverse '' ℱ'
      have hℱ_sub : ℱ ⊆ ω.antiRays := by
        rintro _ ⟨Q', hQ', rfl⟩
        exact (mem_antiRays_iff_reverse_mem_rays ω Q'.reverse).mpr (hℱ' hQ')
      have hℱ_disj : ℱ.Pairwise Subgraph.VertexDisjoint := by
        rintro _ ⟨Q₁, hQ₁, rfl⟩ _ ⟨Q₂, hQ₂, rfl⟩ hne
        exact hdisj' hQ₁ hQ₂ fun h ↦ hne (congrArg Subgraph.reverse h)
      have hcard : ℱ'.encard = ℱ.encard := (Set.InjOn.encard_image hrev_inj.injOn).symm
      rw [hcard]; exact le_iSup₂_of_le ℱ hℱ_sub (le_iSup_of_le hℱ_disj le_rfl)
  obtain ⟨ℱ', hℱ'_sub, hℱ'_disj, hℱ'_card⟩ := inDegree_attained D.reverse ω'
  let ℱ : Set (Subgraph D) := Subgraph.reverse '' ℱ'
  have hcard : ℱ.encard = ℱ'.encard := Set.InjOn.encard_image hrev_inj.injOn
  refine ⟨ℱ, ?_, ?_, hcard.trans (hℱ'_card.trans hdeg_eq.symm)⟩
  · rintro _ ⟨Q', hQ', rfl⟩
    exact (mem_antiRays_iff_reverse_mem_rays ω Q'.reverse).mpr (hℱ'_sub hQ')
  · rintro _ ⟨Q₁, hQ₁, rfl⟩ _ ⟨Q₂, hQ₂, rfl⟩ hne
    exact hℱ'_disj hQ₁ hQ₂ fun h ↦ hne (congrArg Subgraph.reverse h)

/-- `ω.outDegree = ⊤` if and only if `ω.antiRays` contains an infinite pairwise vertex-disjoint
family of anti-rays. -/
theorem outDegree_eq_top_iff (D : Digraph V) (ω : D.End) :
    ω.outDegree = ⊤ ↔
      ∃ ℱ : Set (Subgraph D),
        ℱ ⊆ ω.antiRays ∧ ℱ.Infinite ∧ ℱ.Pairwise Subgraph.VertexDisjoint := by
  refine ⟨fun htop ↦ ?_, fun ⟨ℱ, hℱ_sub, hℱ_inf, hℱ_disj⟩ ↦ ?_⟩
  · obtain ⟨ℱ, hℱ_sub, hℱ_disj, hℱ_card⟩ := outDegree_attained D ω
    rw [htop, Set.encard_eq_top_iff] at hℱ_card; exact ⟨ℱ, hℱ_sub, hℱ_card, hℱ_disj⟩
  · have hle : ℱ.encard ≤ ω.outDegree := le_iSup₂_of_le ℱ hℱ_sub (le_iSup_of_le hℱ_disj le_rfl)
    rw [hℱ_inf.encard_eq, top_le_iff] at hle; exact hle

end EndDegreeAntiRaysAndAttainment

end Papers.arxiv_2412_01514
