module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Tetenov, Dmitry Drozdov, "On the
   intersection of fractal cubes", arXiv:2410.03388, https://arxiv.org/abs/2410.03388. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03388.MeasureFiniteness

/-!
# Cardinality Criteria for $F_{\bm{\alpha}}$ (Section 3.4, Theorem 12)

This module formalizes the positive and repaired results of Theorem 12 (`230823.tex:670-677`)
of Tetenov and Drozdov (`arXiv:2410.03388`):
1. Structural decompositions for maximal vertices (`interSet_eq_fractalCube_of_maximal`) and
   empty-loop vertices (`interSet_eq_biUnion_strictEdges`).
2. Repaired Theorem 12.1 (`interSet_ncard_eq_one_of_chain`): if $\Gamma_{\bm{\alpha}}$ is a
   shortcut-free chain $\bm{\alpha} = \gamma_0 \prec \dots \prec \gamma_p$ with
   $\#G_{\gamma_j,\gamma_{j+1}} = 1$, $G_{\gamma_j} = \emptyset$ ($j < p$), $\#G_{\gamma_p} = 1$,
   and $G_{\gamma_j,\gamma_m} = \emptyset$ ($j + 1 < m$), then $F_{\bm{\alpha}}$ is a singleton.
3. Theorem 12.2 (`interSet_finite_and_ncard_le_of_max_eq_one`,
   `interSet_ncard_eq_of_pairwiseDisjoint`): $F_{\bm{\alpha}}$ is finite and bounded above by the
   sum of edge-digit products over maximal directed edge-chains from $\bm{\alpha}$, with exact
   equality under branchwise disjointness.
4. Theorem 12.3 (`interSet_countable_of_le_one`) and Theorem 12.4
   (`interSet_uncountable_of_two_le`): countability iff $\#G_{\bm{\beta}} \le 1$ for every vertex
   $\bm{\beta} \in \Gamma_{\bm{\alpha}}$.
-/

open Set Metric

namespace Papers.arxiv_2410_03388

public section

/-! ### Shared Maximal-Vertex and Edge-Union Decompositions -/

lemma fractalCube_singleton {k n : ℕ} (hn : 2 ≤ n) (d : Fin k → ℤ) :
    fractalCube n ({d} : Finset (Fin k → ℤ)) = {((n : ℝ) - 1)⁻¹ • toEuc d} := by
  refine (eq_fractalCube_of_isCompact_fixed hn isCompact_singleton
    (fun _ ↦ ⟨_, rfl⟩) ?_).symm
  simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, image_singleton]
  exact congrArg singleton (digitSim_fixedPoint hn d).symm

lemma interSet_eq_fractalCube_of_maximal {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    {α : FaceCode k} (hmax : ¬ ∃ β : FaceCode k, structReach n D₁ D₂ α β) :
    interSet n D₁ D₂ α = fractalCube n (interDigit n D₁ D₂ α) := by
  by_cases hne : (interSet n D₁ D₂ α).Nonempty
  · have hno : ∀ β : FaceCode k, ¬ structReach n D₁ D₂ α β := fun β h ↦ hmax ⟨β, h⟩
    have hfix : interSet n D₁ D₂ α =
        ⋃ d ∈ interDigit n D₁ D₂ α, digitSim n d '' interSet n D₁ D₂ α := by
      have h := interSet_eq_self_op_union_biUnion_reach hn hD₁ hD₂ α
      simp only [hno, iUnion_false, iUnion_empty, union_empty, structOp_apply,
        ← interDigit_def] at h
      exact h
    exact eq_fractalCube_of_isCompact_fixed hn (isCompact_interSet D₁ D₂ α) (fun _ ↦ hne) hfix
  · have hemp : interSet n D₁ D₂ α = ∅ := not_nonempty_iff_eq_empty.mp hne
    have hGe : interDigit n D₁ D₂ α = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro g hg
      have hmem := fixedPoint_interDigit_mem_interSet hn hD₁ hD₂ hg
      rw [hemp] at hmem
      exact hmem
    rw [hemp, hGe, fractalCube_empty]

/-- Direct strict structural successors of $\bm{\alpha}$ in $\Gamma_\Sigma$. -/
noncomputable def nextStructEdges {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ))
    (α : FaceCode k) : Finset (FaceCode k) :=
  by
    classical
    exact Finset.univ.filter fun β : FaceCode k ↦ α ≠ β ∧ structEdge n D₁ D₂ α β

lemma mem_nextStructEdges_iff {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β : FaceCode k} :
    β ∈ nextStructEdges n D₁ D₂ α ↔ α ≠ β ∧ structEdge n D₁ D₂ α β := by
  classical
  simp [nextStructEdges]

lemma interSet_eq_biUnion_strictEdges {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    {α : FaceCode k} (hGα : interDigit n D₁ D₂ α = ∅) :
    interSet n D₁ D₂ α =
      ⋃ β ∈ nextStructEdges n D₁ D₂ α,
        ⋃ g ∈ edgeDigit n D₁ D₂ α β, digitSim n g '' interSet n D₁ D₂ β := by
  have h := interSet_eq_self_op_union_biUnion_reach hn hD₁ hD₂ α
  rw [structOp_apply, ← interDigit_def, hGα] at h
  simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, empty_union] at h
  rw [h]
  ext x
  simp only [mem_iUnion, exists_prop, structOp_apply, mem_image, mem_nextStructEdges_iff]
  constructor
  · rintro ⟨β, hreach, g, hg, y, hy, rfl⟩
    have hstrict := structReach_strict_le hreach
    exact ⟨β, ⟨hstrict.2, structEdge_iff.mpr ⟨hstrict.1, ⟨g, hg⟩, ⟨y, hy⟩⟩⟩, g, hg, y, hy, rfl⟩
  · rintro ⟨β, ⟨hne, hedge⟩, g, hg, y, hy, rfl⟩
    exact ⟨β, structReach_single hne hedge, g, hg, y, hy, rfl⟩

/-! ### Repaired Theorem 12.1: Shortcut-Free Chain Singleton Criterion -/

/-- Repaired Theorem 12.1 (`230823.tex:671-672`): if $\Gamma_{\bm{\alpha}}$ is a shortcut-free
chain $\bm{\alpha} = \gamma_0 \prec \dots \prec \gamma_p$ with $\#G_{\gamma_j,\gamma_{j+1}} = 1$,
$G_{\gamma_j} = \emptyset$ ($j < p$), $\#G_{\gamma_p} = 1$, and $G_{\gamma_j,\gamma_m} = \emptyset$
for all $j + 1 < m$, then $F_{\bm{\alpha}}$ is a singleton (`ncard = 1`). -/
theorem interSet_ncard_eq_one_of_chain {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    {α : FaceCode k} {p : ℕ} (γ : Fin (p + 1) → FaceCode k)
    (h0 : γ 0 = α)
    (hchain : ∀ i j : Fin (p + 1), i < j → structReach n D₁ D₂ (γ i) (γ j))
    (hverts : ∀ β : FaceCode k, structReachEq n D₁ D₂ α β ↔ ∃ j : Fin (p + 1), β = γ j)
    (hstep : ∀ j : Fin p, (edgeDigit n D₁ D₂ (γ j.castSucc) (γ j.succ)).card = 1 ∧
      interDigit n D₁ D₂ (γ j.castSucc) = ∅)
    (hlast : (interDigit n D₁ D₂ (γ (Fin.last p))).card = 1)
    (hnoshort : ∀ j m : Fin (p + 1), j.1 + 1 < m.1 → edgeDigit n D₁ D₂ (γ j) (γ m) = ∅) :
    (interSet n D₁ D₂ α).ncard = 1 := by
  have hsingle : ∀ d : ℕ, ∀ j : Fin (p + 1), p - j.1 = d →
      ∃ x : EuclideanSpace ℝ (Fin k), interSet n D₁ D₂ (γ j) = {x} := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hj_val : j.1 = p := by have := j.isLt; omega
      have hj_eq : j = Fin.last p := Fin.ext hj_val
      subst hj_eq
      have hmax : ¬ ∃ β : FaceCode k, structReach n D₁ D₂ (γ (Fin.last p)) β := by
        rintro ⟨β, hβ⟩
        have h0j : structReachEq n D₁ D₂ α (γ (Fin.last p)) :=
          (hverts (γ (Fin.last p))).mpr ⟨Fin.last p, rfl⟩
        have hαβ : structReachEq n D₁ D₂ α β :=
          structReachEq_trans h0j (structReachEq_of_reach hβ)
        obtain ⟨m, rfl⟩ := (hverts β).mp hαβ
        rcases lt_trichotomy m (Fin.last p) with hlt | heq | hgt
        · exact structReach_asymm hβ (hchain m (Fin.last p) hlt)
        · rw [heq] at hβ; exact structReach_irrefl _ hβ
        · have h1 : m.1 < p + 1 := m.isLt
          have h2 : p < m.1 := Fin.lt_def.mp hgt
          omega
      obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hlast
      refine ⟨((n : ℝ) - 1)⁻¹ • toEuc g, ?_⟩
      rw [interSet_eq_fractalCube_of_maximal hn hD₁ hD₂ hmax, hg, fractalCube_singleton hn g]
    | succ d ih =>
      intro j hj
      have hj_lt : j.1 < p := by omega
      let j₀ : Fin p := ⟨j.1, hj_lt⟩
      have hj_cast : j = j₀.castSucc := Fin.ext rfl
      have hsucc_eq : p - j₀.succ.1 = d := by simp [j₀]; omega
      obtain ⟨y, hy⟩ := ih j₀.succ hsucc_eq
      obtain ⟨g, hg⟩ := Finset.card_eq_one.mp (hstep j₀).1
      have hG_emp : interDigit n D₁ D₂ (γ j) = ∅ := by rw [hj_cast]; exact (hstep j₀).2
      refine ⟨digitSim n g y, ?_⟩
      rw [interSet_eq_biUnion_strictEdges hn hD₁ hD₂ hG_emp]
      ext x
      simp only [mem_iUnion, exists_prop, mem_nextStructEdges_iff, mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨β, ⟨hne_β, hedge⟩, g', hg', z, hz, rfl⟩
        have hαj : structReachEq n D₁ D₂ α (γ j) := (hverts (γ j)).mpr ⟨j, rfl⟩
        have hαβ : structReachEq n D₁ D₂ α β :=
          structReachEq_trans hαj (structReachEq_of_reach (structReach_single hne_β hedge))
        obtain ⟨m, rfl⟩ := (hverts β).mp hαβ
        have hm_gt : j < m := by
          rcases lt_trichotomy j m with hlt | rfl | hgt
          · exact hlt
          · exact absurd rfl hne_β
          · exact False.elim (structReach_asymm (structReach_single hne_β hedge) (hchain m j hgt))
        have hm_le : m.1 ≤ j.1 + 1 := by
          by_contra hgt
          have hshort : j.1 + 1 < m.1 := Nat.lt_of_not_ge hgt
          rw [hnoshort j m hshort] at hg'
          exact Finset.notMem_empty _ hg'
        have hm_eq : m = j₀.succ := Fin.ext (by simp [j₀]; omega)
        subst hm_eq
        rw [hj_cast] at hg'
        rw [hg, Finset.mem_singleton] at hg'
        rw [hy, mem_singleton_iff] at hz
        subst hg'; subst hz; rfl
      · rintro rfl
        have hedge : structEdge n D₁ D₂ (γ j) (γ j₀.succ) := by
          rw [hj_cast]
          exact structEdge_iff.mpr ⟨(structReach_strict_le (hchain j₀.castSucc j₀.succ
            Fin.castSucc_lt_succ)).1, ⟨g, by rw [hg]; exact Finset.mem_singleton_self g⟩,
            ⟨y, by rw [hy]; rfl⟩⟩
        have hne_j : γ j ≠ γ j₀.succ := by
          rw [hj_cast]
          exact (structReach_strict_le (hchain j₀.castSucc j₀.succ
            Fin.castSucc_lt_succ)).2
        refine ⟨γ j₀.succ, ⟨hne_j, hedge⟩, g, ?_, y, ?_, rfl⟩
        · rw [hj_cast, hg]; exact Finset.mem_singleton_self g
        · rw [hy]; rfl
  obtain ⟨x, hx⟩ := hsingle p 0 (by simp)
  rw [h0] at hx
  rw [hx, Set.ncard_singleton]

/-! ### Theorem 12.2: Maximal-Chain Enumeration, Upper Bound, and Exact Equality -/

lemma faceWeight_lt_of_strict_le {k : ℕ} {α β : FaceCode k} (hle : α ≤ β) (hne : α ≠ β) :
    faceWeight α < faceWeight β := by
  have hss : faceCompIdx α ⊂ faceCompIdx β := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨FaceCode.faceCompIdx_subset_of_le hle, fun heq ↦ hne ?_⟩
    ext i
    by_cases hi : α.val i = 0
    · have hbi : β.val i = 0 := by
        by_contra hb0
        have hi_mem : i ∈ faceCompIdx β := mem_faceCompIdx_iff.mpr hb0
        rw [← heq, mem_faceCompIdx_iff] at hi_mem
        exact hi_mem hi
      rw [hi, hbi]
    · exact FaceCode.le_iff.mp hle i hi
  rw [faceWeight_def, faceWeight_def]
  exact Finset.card_lt_card hss

lemma faceWeight_le {k : ℕ} (α : FaceCode k) : faceWeight α ≤ k := by
  have h := card_faceIdx_add_faceWeight α
  omega

lemma nextStructEdges_nonempty_iff {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α : FaceCode k} :
    (nextStructEdges n D₁ D₂ α).Nonempty ↔ ∃ β : FaceCode k, structReach n D₁ D₂ α β := by
  constructor
  · rintro ⟨β, hβ⟩
    obtain ⟨hne, hedge⟩ := mem_nextStructEdges_iff.mp hβ
    exact ⟨β, structReach_single hne hedge⟩
  · rintro ⟨β, hreach⟩
    obtain ⟨p, hp, γ, h0, _, hstep⟩ := structReach_exists_chain hreach
    let j0 : Fin p := ⟨0, hp⟩
    have h0c : γ j0.castSucc = α := h0
    refine ⟨γ j0.succ, mem_nextStructEdges_iff.mpr ?_⟩
    rw [← h0c]
    exact hstep j0

/-- Auxiliary fuel-bounded enumeration of maximal directed edge-chains from $\bm{\alpha}$. -/
noncomputable def maxEdgeChainsAux {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) :
    ℕ → FaceCode k → Finset (List (FaceCode k))
  | 0, α => by
      classical
      exact if (interSet n D₁ D₂ α).Nonempty ∧ ¬ ∃ β, structReach n D₁ D₂ α β then {[α]} else ∅
  | fuel + 1, α => by
      classical
      exact if (interSet n D₁ D₂ α).Nonempty then
        if (nextStructEdges n D₁ D₂ α).Nonempty then
          (nextStructEdges n D₁ D₂ α).biUnion fun β ↦
            (maxEdgeChainsAux n D₁ D₂ fuel β).image (α :: ·)
        else {[α]}
      else ∅

/-- Finite set of all directed edge-chains from $\bm{\alpha}$ to maximal vertices of
$\Gamma_{\bm{\alpha}}$ (empty if $F_{\bm{\alpha}} = \emptyset$). -/
noncomputable def maxEdgeChains {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ))
    (α : FaceCode k) : Finset (List (FaceCode k)) :=
  maxEdgeChainsAux n D₁ D₂ (k + 1) α

/-- Product $\prod_{j=1}^{p-1} \#G_{\bm{\alpha}_j \bm{\alpha}_{j+1}}$ along a chain in
$\Gamma_\Sigma$. -/
def chainEdgeProd {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) : List (FaceCode k) → ℕ
  | [] => 1
  | [_] => 1
  | α :: β :: rest => (edgeDigit n D₁ D₂ α β).card * chainEdgeProd n D₁ D₂ (β :: rest)

@[simp] lemma chainEdgeProd_nil {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} :
    chainEdgeProd n D₁ D₂ [] = 1 := by simp [chainEdgeProd]

@[simp] lemma chainEdgeProd_singleton {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} (α : FaceCode k) :
    chainEdgeProd n D₁ D₂ [α] = 1 := by simp [chainEdgeProd]

@[simp] lemma chainEdgeProd_cons_cons {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)}
    (α β : FaceCode k) (rest : List (FaceCode k)) :
    chainEdgeProd n D₁ D₂ (α :: β :: rest) =
      (edgeDigit n D₁ D₂ α β).card * chainEdgeProd n D₁ D₂ (β :: rest) := by
  simp [chainEdgeProd]

private lemma maxEdgeChainsAux_fuel_congr {k n : ℕ} (D₁ D₂ : Finset (Fin k → ℤ)) :
    ∀ (m : ℕ) (α : FaceCode k) (f₁ f₂ : ℕ),
      k - faceWeight α ≤ m → m ≤ f₁ → m ≤ f₂ →
      maxEdgeChainsAux n D₁ D₂ f₁ α = maxEdgeChainsAux n D₁ D₂ f₂ α
  | 0, α, f₁, f₂, hm, _, _ => by
    classical
    have hno : ¬ ∃ β : FaceCode k, structReach n D₁ D₂ α β := by
      rintro ⟨β, hβ⟩
      have hst := structReach_strict_le hβ
      have hlt := faceWeight_lt_of_strict_le hst.1 hst.2
      have hle := faceWeight_le β
      omega
    have hnext_emp : ¬ (nextStructEdges n D₁ D₂ α).Nonempty := by
      rwa [nextStructEdges_nonempty_iff]
    by_cases hne : (interSet n D₁ D₂ α).Nonempty
    · cases f₁ <;> cases f₂
      · rfl
      · simp only [maxEdgeChainsAux, hne, hnext_emp, ↓reduceIte]
        split_ifs with h
        · rfl
        · exact absurd ⟨trivial, hno⟩ h
      · simp only [maxEdgeChainsAux, hne, hnext_emp, ↓reduceIte]
        split_ifs with h
        · rfl
        · exact absurd ⟨trivial, hno⟩ h
      · simp only [maxEdgeChainsAux, hne, hnext_emp, ↓reduceIte]
    · cases f₁ <;> cases f₂ <;> simp [maxEdgeChainsAux, hne]
  | m + 1, α, f₁, f₂, hm, hf₁, hf₂ => by
    classical
    rcases f₁ with _ | f₁; · omega
    rcases f₂ with _ | f₂; · omega
    simp only [maxEdgeChainsAux]
    by_cases hne : (interSet n D₁ D₂ α).Nonempty
    · by_cases hnext : (nextStructEdges n D₁ D₂ α).Nonempty
      · simp only [hne, hnext, ↓reduceIte]
        refine Finset.biUnion_congr rfl fun β hβ ↦ ?_
        obtain ⟨hne_β, hedge⟩ := mem_nextStructEdges_iff.mp hβ
        have hlt := faceWeight_lt_of_strict_le (structEdge_iff.mp hedge).1 hne_β
        have hle_m : k - faceWeight β ≤ m := by
          have := faceWeight_le β
          omega
        rw [maxEdgeChainsAux_fuel_congr D₁ D₂ m β f₁ f₂ hle_m (by omega) (by omega)]
      · simp [hne, hnext]
    · simp [hne]

private lemma maxEdgeChainsAux_head {k n : ℕ} (D₁ D₂ : Finset (Fin k → ℤ)) :
    ∀ (f : ℕ) (α : FaceCode k) (c : List (FaceCode k)),
      c ∈ maxEdgeChainsAux n D₁ D₂ f α → ∃ t, c = α :: t
  | 0, α, c, hc => by
    classical
    simp only [maxEdgeChainsAux] at hc
    split_ifs at hc with h
    · rw [Finset.mem_singleton] at hc; exact ⟨[], hc⟩
    · exact absurd hc (Finset.notMem_empty _)
  | f + 1, α, c, hc => by
    classical
    simp only [maxEdgeChainsAux] at hc
    split_ifs at hc with h1 h2
    · rcases Finset.mem_biUnion.mp hc with ⟨β, _, hcm⟩
      rcases Finset.mem_image.mp hcm with ⟨c', _, rfl⟩
      exact ⟨c', rfl⟩
    · rw [Finset.mem_singleton] at hc; exact ⟨[], hc⟩
    · exact absurd hc (Finset.notMem_empty _)

lemma maxEdgeChains_empty_of_not_nonempty {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)}
    {α : FaceCode k} (h : ¬ (interSet n D₁ D₂ α).Nonempty) :
    maxEdgeChains n D₁ D₂ α = ∅ := by
  classical
  simp [maxEdgeChains, maxEdgeChainsAux, h]

lemma maxEdgeChains_singleton_of_maximal {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)}
    {α : FaceCode k} (hne : (interSet n D₁ D₂ α).Nonempty)
    (hmax : ¬ ∃ β : FaceCode k, structReach n D₁ D₂ α β) :
    maxEdgeChains n D₁ D₂ α = {[α]} := by
  classical
  have hnext : ¬ (nextStructEdges n D₁ D₂ α).Nonempty := by
    rwa [nextStructEdges_nonempty_iff]
  simp [maxEdgeChains, maxEdgeChainsAux, hne, hnext]

lemma maxEdgeChains_eq_biUnion {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α : FaceCode k}
    (hne : (interSet n D₁ D₂ α).Nonempty) (hnext : (nextStructEdges n D₁ D₂ α).Nonempty) :
    maxEdgeChains n D₁ D₂ α =
      (nextStructEdges n D₁ D₂ α).biUnion fun β ↦
        (maxEdgeChains n D₁ D₂ β).image (α :: ·) := by
  classical
  have hlhs : maxEdgeChains n D₁ D₂ α =
      (nextStructEdges n D₁ D₂ α).biUnion fun β ↦
        (maxEdgeChainsAux n D₁ D₂ k β).image (α :: ·) := by
    change maxEdgeChainsAux n D₁ D₂ (k + 1) α = _
    simp only [maxEdgeChainsAux, hne, hnext, ↓reduceIte]
  rw [hlhs]
  refine Finset.biUnion_congr rfl fun β _ ↦ ?_
  have hle_m : k - faceWeight β ≤ k := Nat.sub_le k _
  rw [show maxEdgeChains n D₁ D₂ β = maxEdgeChainsAux n D₁ D₂ (k + 1) β from rfl,
    maxEdgeChainsAux_fuel_congr D₁ D₂ (k - faceWeight β) β k (k + 1)
      le_rfl hle_m (Nat.le_trans hle_m (Nat.le_succ k))]

lemma sum_chainEdgeProd_maxEdgeChains_step {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)}
    {α : FaceCode k} (hne : (interSet n D₁ D₂ α).Nonempty)
    (hnext : (nextStructEdges n D₁ D₂ α).Nonempty) :
    ∑ c ∈ maxEdgeChains n D₁ D₂ α, chainEdgeProd n D₁ D₂ c =
      ∑ β ∈ nextStructEdges n D₁ D₂ α,
        (edgeDigit n D₁ D₂ α β).card *
          ∑ c ∈ maxEdgeChains n D₁ D₂ β, chainEdgeProd n D₁ D₂ c := by
  classical
  rw [maxEdgeChains_eq_biUnion hne hnext, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      obtain ⟨t, rfl⟩ := maxEdgeChainsAux_head D₁ D₂ (k + 1) β c hc
      simp
    · intro c₁ _ c₂ _ h
      exact (List.cons_eq_cons.mp h).2
  · intro β₁ _ β₂ _ hne_β
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc₁ hc₂
    rcases Finset.mem_image.mp hc₁ with ⟨c₁, hc₁', rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨c₂, hc₂', hc_eq⟩
    obtain ⟨t₁, rfl⟩ := maxEdgeChainsAux_head D₁ D₂ (k + 1) β₁ c₁ hc₁'
    obtain ⟨t₂, rfl⟩ := maxEdgeChainsAux_head D₁ D₂ (k + 1) β₂ c₂ hc₂'
    exact hne_β (List.cons_eq_cons.mp (List.cons_eq_cons.mp hc_eq).2).1.symm

private lemma ncard_biUnion_finset_le {α ι : Type*} (s : Finset ι) (f : ι → Set α) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma finite_and_ncard_biUnion_finset_eq {α ι : Type*} (s : Finset ι) (f : ι → Set α)
    (hf : ∀ i ∈ s, (f i).Finite) (hdisj : (s : Set ι).PairwiseDisjoint f) :
    (⋃ i ∈ s, f i).Finite ∧ (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    have hf_i : (f i).Finite := hf i (Finset.mem_insert_self i s)
    have hf_s : ∀ j ∈ s, (f j).Finite := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hdisj_s : (s : Set ι).PairwiseDisjoint f :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert i s))
    obtain ⟨hfin_s, hnc_s⟩ := ih hf_s hdisj_s
    have hdisj_i : Disjoint (f i) (⋃ j ∈ s, f j) := by
      rw [Set.disjoint_iUnion₂_right]
      intro j hj
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self i s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) (fun h ↦ hi (h ▸ hj))
    exact ⟨hf_i.union hfin_s, by rw [Set.ncard_union_eq hdisj_i hf_i hfin_s, hnc_s]⟩

private lemma interSet_finite_and_ncard_le_aux {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) :
    ∀ (m : ℕ) (α : FaceCode k),
      k - faceWeight α ≤ m →
      (∀ β : FaceCode k, structReachEq n D₁ D₂ α β → (interSet n D₁ D₂ β).Nonempty →
        ((¬ ∃ γ, structReach n D₁ D₂ β γ) → (interDigit n D₁ D₂ β).card = 1) ∧
        ((∃ γ, structReach n D₁ D₂ β γ) → interDigit n D₁ D₂ β = ∅)) →
      (interSet n D₁ D₂ α).Finite ∧
        (interSet n D₁ D₂ α).ncard ≤ ∑ c ∈ maxEdgeChains n D₁ D₂ α, chainEdgeProd n D₁ D₂ c := by
  intro m
  induction m with
  | zero =>
    intro α hm hcond
    have hmax : ¬ ∃ β : FaceCode k, structReach n D₁ D₂ α β := by
      rintro ⟨β, hβ⟩
      have hst := structReach_strict_le hβ
      have hlt := faceWeight_lt_of_strict_le hst.1 hst.2
      have hle := faceWeight_le β
      omega
    by_cases hne : (interSet n D₁ D₂ α).Nonempty
    · have hcard : (interDigit n D₁ D₂ α).card = 1 :=
        (hcond α (structReachEq_refl _ _ _) hne).1 hmax
      obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hcard
      have hF_eq : interSet n D₁ D₂ α = {((n : ℝ) - 1)⁻¹ • toEuc g} := by
        rw [interSet_eq_fractalCube_of_maximal hn hD₁ hD₂ hmax, hg, fractalCube_singleton hn g]
      rw [hF_eq, maxEdgeChains_singleton_of_maximal hne hmax]
      simp [chainEdgeProd]
    · have hemp : interSet n D₁ D₂ α = ∅ := not_nonempty_iff_eq_empty.mp hne
      rw [hemp, maxEdgeChains_empty_of_not_nonempty hne]
      simp
  | succ m ih =>
    intro α hm hcond
    by_cases hne : (interSet n D₁ D₂ α).Nonempty
    · by_cases hex : ∃ β : FaceCode k, structReach n D₁ D₂ α β
      · have hGα : interDigit n D₁ D₂ α = ∅ :=
          (hcond α (structReachEq_refl _ _ _) hne).2 hex
        have hnext : (nextStructEdges n D₁ D₂ α).Nonempty :=
          nextStructEdges_nonempty_iff.mpr hex
        have hsub : ∀ β ∈ nextStructEdges n D₁ D₂ α,
            (interSet n D₁ D₂ β).Finite ∧
              (interSet n D₁ D₂ β).ncard ≤
                ∑ c ∈ maxEdgeChains n D₁ D₂ β, chainEdgeProd n D₁ D₂ c := by
          intro β hβ
          obtain ⟨hne_β, hedge⟩ := mem_nextStructEdges_iff.mp hβ
          have hlt := faceWeight_lt_of_strict_le (structEdge_iff.mp hedge).1 hne_β
          have hle_m : k - faceWeight β ≤ m := by
            have := faceWeight_le β
            omega
          refine ih β hle_m fun γ hβγ hγ_ne ↦ ?_
          exact hcond γ (structReachEq_trans
            (structReachEq_of_reach (structReach_single hne_β hedge)) hβγ) hγ_ne
        rw [interSet_eq_biUnion_strictEdges hn hD₁ hD₂ hGα]
        refine ⟨?_, ?_⟩
        · refine (nextStructEdges n D₁ D₂ α).finite_toSet.biUnion fun β hβ ↦ ?_
          refine (edgeDigit n D₁ D₂ α β).finite_toSet.biUnion fun g _ ↦ ?_
          exact (hsub β hβ).1.image _
        · rw [sum_chainEdgeProd_maxEdgeChains_step hne hnext]
          refine (ncard_biUnion_finset_le _ _).trans ?_
          refine Finset.sum_le_sum fun β hβ ↦ ?_
          refine (ncard_biUnion_finset_le _ _).trans ?_
          have himg : ∀ g : Fin k → ℤ,
              (digitSim n g '' interSet n D₁ D₂ β).ncard = (interSet n D₁ D₂ β).ncard :=
            fun g ↦ Set.ncard_image_of_injective _ (bijective_digitSim hn g).injective
          simp only [himg, Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_left _ (hsub β hβ).2
      · have hcard : (interDigit n D₁ D₂ α).card = 1 :=
          (hcond α (structReachEq_refl _ _ _) hne).1 hex
        obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hcard
        have hF_eq : interSet n D₁ D₂ α = {((n : ℝ) - 1)⁻¹ • toEuc g} := by
          rw [interSet_eq_fractalCube_of_maximal hn hD₁ hD₂ hex, hg, fractalCube_singleton hn g]
        rw [hF_eq, maxEdgeChains_singleton_of_maximal hne hex]
        simp [chainEdgeProd]
    · have hemp : interSet n D₁ D₂ α = ∅ := not_nonempty_iff_eq_empty.mp hne
      rw [hemp, maxEdgeChains_empty_of_not_nonempty hne]
      simp

/-- Theorem 12.2, Finiteness and Chain-Product Upper Bound (`230823.tex:673-674`): if every
maximal vertex $\bm{\beta}$ in $\Gamma_{\bm{\alpha}}$ satisfies $\#G_{\bm{\beta}} = 1$ and every
non-maximal vertex satisfies $G_{\bm{\beta}} = \emptyset$, then $F_{\bm{\alpha}}$ is finite and
$\#F_{\bm{\alpha}}$ is bounded above by the sum of edge-digit products over maximal directed
edge-chains from $\bm{\alpha}$. -/
theorem interSet_finite_and_ncard_le_of_max_eq_one {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    (α : FaceCode k)
    (hcond : ∀ β : FaceCode k, structReachEq n D₁ D₂ α β → (interSet n D₁ D₂ β).Nonempty →
      ((¬ ∃ γ, structReach n D₁ D₂ β γ) → (interDigit n D₁ D₂ β).card = 1) ∧
      ((∃ γ, structReach n D₁ D₂ β γ) → interDigit n D₁ D₂ β = ∅)) :
    (interSet n D₁ D₂ α).Finite ∧
      (interSet n D₁ D₂ α).ncard ≤ ∑ c ∈ maxEdgeChains n D₁ D₂ α, chainEdgeProd n D₁ D₂ c :=
  interSet_finite_and_ncard_le_aux hn hD₁ hD₂ k α (Nat.sub_le k _) hcond

private lemma interSet_ncard_eq_aux {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) :
    ∀ (m : ℕ) (α : FaceCode k),
      k - faceWeight α ≤ m →
      (∀ β : FaceCode k, structReachEq n D₁ D₂ α β → (interSet n D₁ D₂ β).Nonempty →
        ((¬ ∃ γ, structReach n D₁ D₂ β γ) → (interDigit n D₁ D₂ β).card = 1) ∧
        ((∃ γ, structReach n D₁ D₂ β γ) → interDigit n D₁ D₂ β = ∅)) →
      (∀ β : FaceCode k, structReachEq n D₁ D₂ α β → (interSet n D₁ D₂ β).Nonempty →
        ∀ γ₁ ∈ nextStructEdges n D₁ D₂ β, ∀ g₁ ∈ edgeDigit n D₁ D₂ β γ₁,
        ∀ γ₂ ∈ nextStructEdges n D₁ D₂ β, ∀ g₂ ∈ edgeDigit n D₁ D₂ β γ₂,
          (γ₁ ≠ γ₂ ∨ g₁ ≠ g₂) →
            Disjoint (digitSim n g₁ '' interSet n D₁ D₂ γ₁)
              (digitSim n g₂ '' interSet n D₁ D₂ γ₂)) →
      (interSet n D₁ D₂ α).Finite ∧
        (interSet n D₁ D₂ α).ncard =
          ∑ c ∈ maxEdgeChains n D₁ D₂ α, chainEdgeProd n D₁ D₂ c := by
  classical
  intro m
  induction m with
  | zero =>
    intro α hm hcond _
    have hmax : ¬ ∃ β : FaceCode k, structReach n D₁ D₂ α β := by
      rintro ⟨β, hβ⟩
      have hst := structReach_strict_le hβ
      have hlt := faceWeight_lt_of_strict_le hst.1 hst.2
      have hle := faceWeight_le β
      omega
    by_cases hne : (interSet n D₁ D₂ α).Nonempty
    · have hcard : (interDigit n D₁ D₂ α).card = 1 :=
        (hcond α (structReachEq_refl _ _ _) hne).1 hmax
      obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hcard
      have hF_eq : interSet n D₁ D₂ α = {((n : ℝ) - 1)⁻¹ • toEuc g} := by
        rw [interSet_eq_fractalCube_of_maximal hn hD₁ hD₂ hmax, hg, fractalCube_singleton hn g]
      rw [hF_eq, maxEdgeChains_singleton_of_maximal hne hmax]
      simp [chainEdgeProd]
    · have hemp : interSet n D₁ D₂ α = ∅ := not_nonempty_iff_eq_empty.mp hne
      rw [hemp, maxEdgeChains_empty_of_not_nonempty hne]
      simp
  | succ m ih =>
    intro α hm hcond hdisj
    by_cases hne : (interSet n D₁ D₂ α).Nonempty
    · by_cases hex : ∃ β : FaceCode k, structReach n D₁ D₂ α β
      · have hGα : interDigit n D₁ D₂ α = ∅ :=
          (hcond α (structReachEq_refl _ _ _) hne).2 hex
        have hnext : (nextStructEdges n D₁ D₂ α).Nonempty :=
          nextStructEdges_nonempty_iff.mpr hex
        have hsub : ∀ β ∈ nextStructEdges n D₁ D₂ α,
            (interSet n D₁ D₂ β).Finite ∧
              (interSet n D₁ D₂ β).ncard =
                ∑ c ∈ maxEdgeChains n D₁ D₂ β, chainEdgeProd n D₁ D₂ c := by
          intro β hβ
          obtain ⟨hne_β, hedge⟩ := mem_nextStructEdges_iff.mp hβ
          have hlt := faceWeight_lt_of_strict_le (structEdge_iff.mp hedge).1 hne_β
          have hle_m : k - faceWeight β ≤ m := by
            have := faceWeight_le β
            omega
          have hαβ : structReachEq n D₁ D₂ α β :=
            structReachEq_of_reach (structReach_single hne_β hedge)
          exact ih β hle_m
            (fun γ hβγ hγ_ne ↦ hcond γ (structReachEq_trans hαβ hβγ) hγ_ne)
            (fun γ hβγ hγ_ne ↦ hdisj γ (structReachEq_trans hαβ hβγ) hγ_ne)
        let S : Finset (Σ β : FaceCode k, Fin k → ℤ) :=
          (nextStructEdges n D₁ D₂ α).sigma fun β ↦ edgeDigit n D₁ D₂ α β
        let f : (Σ β : FaceCode k, Fin k → ℤ) → Set (EuclideanSpace ℝ (Fin k)) :=
          fun p ↦ digitSim n p.2 '' interSet n D₁ D₂ p.1
        have hF_eq : interSet n D₁ D₂ α = ⋃ p ∈ S, f p := by
          rw [interSet_eq_biUnion_strictEdges hn hD₁ hD₂ hGα]
          ext x
          simp only [mem_iUnion, exists_prop, Finset.mem_sigma, S, f]
          constructor
          · rintro ⟨β, hβ, g, hg, hx⟩
            exact ⟨⟨β, g⟩, ⟨hβ, hg⟩, hx⟩
          · rintro ⟨⟨β, g⟩, ⟨hβ, hg⟩, hx⟩
            exact ⟨β, hβ, g, hg, hx⟩
        have hf_fin : ∀ p ∈ S, (f p).Finite := by
          rintro ⟨β, g⟩ hp
          rw [Finset.mem_sigma] at hp
          exact (hsub β hp.1).1.image _
        have hf_disj : (S : Set (Σ β : FaceCode k, Fin k → ℤ)).PairwiseDisjoint f := by
          rintro ⟨β₁, g₁⟩ h1 ⟨β₂, g₂⟩ h2 hne_p
          rw [Finset.mem_coe, Finset.mem_sigma] at h1 h2
          have hne_or : β₁ ≠ β₂ ∨ g₁ ≠ g₂ := by
            by_contra hnone
            push Not at hnone
            exact hne_p (by cases hnone.1; cases hnone.2; rfl)
          exact hdisj α (structReachEq_refl _ _ _) hne β₁ h1.1 g₁ h1.2 β₂ h2.1 g₂ h2.2 hne_or
        obtain ⟨hfin, hnc⟩ := finite_and_ncard_biUnion_finset_eq S f hf_fin hf_disj
        rw [hF_eq]
        refine ⟨hfin, ?_⟩
        rw [hnc, Finset.sum_sigma, sum_chainEdgeProd_maxEdgeChains_step hne hnext]
        refine Finset.sum_congr rfl fun β hβ ↦ ?_
        have himg : ∀ g : Fin k → ℤ,
            (f ⟨β, g⟩).ncard = (interSet n D₁ D₂ β).ncard := fun g ↦
          Set.ncard_image_of_injective _ (bijective_digitSim hn g).injective
        simp only [himg, Finset.sum_const, smul_eq_mul, (hsub β hβ).2]
      · have hcard : (interDigit n D₁ D₂ α).card = 1 :=
          (hcond α (structReachEq_refl _ _ _) hne).1 hex
        obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hcard
        have hF_eq : interSet n D₁ D₂ α = {((n : ℝ) - 1)⁻¹ • toEuc g} := by
          rw [interSet_eq_fractalCube_of_maximal hn hD₁ hD₂ hex, hg, fractalCube_singleton hn g]
        rw [hF_eq, maxEdgeChains_singleton_of_maximal hne hex]
        simp [chainEdgeProd]
    · have hemp : interSet n D₁ D₂ α = ∅ := not_nonempty_iff_eq_empty.mp hne
      rw [hemp, maxEdgeChains_empty_of_not_nonempty hne]
      simp

/-- Repaired Theorem 12.2, Cardinality Equality (`230823.tex:673-674`): under the hypotheses of
Theorem 12.2 together with branchwise disjointness of `digitSim n g '' F_γ` across distinct
outgoing `(γ, g)` pairs from every vertex `β` in $\Gamma_{\bm{\alpha}}$, `#F_α` equals the sum
of edge-digit products over maximal directed edge-chains from $\bm{\alpha}$. -/
theorem interSet_ncard_eq_of_pairwiseDisjoint {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    (α : FaceCode k)
    (hcond : ∀ β : FaceCode k, structReachEq n D₁ D₂ α β → (interSet n D₁ D₂ β).Nonempty →
      ((¬ ∃ γ, structReach n D₁ D₂ β γ) → (interDigit n D₁ D₂ β).card = 1) ∧
      ((∃ γ, structReach n D₁ D₂ β γ) → interDigit n D₁ D₂ β = ∅))
    (hdisj : ∀ β : FaceCode k, structReachEq n D₁ D₂ α β → (interSet n D₁ D₂ β).Nonempty →
      ∀ γ₁ ∈ nextStructEdges n D₁ D₂ β, ∀ g₁ ∈ edgeDigit n D₁ D₂ β γ₁,
      ∀ γ₂ ∈ nextStructEdges n D₁ D₂ β, ∀ g₂ ∈ edgeDigit n D₁ D₂ β γ₂,
        (γ₁ ≠ γ₂ ∨ g₁ ≠ g₂) →
          Disjoint (digitSim n g₁ '' interSet n D₁ D₂ γ₁)
            (digitSim n g₂ '' interSet n D₁ D₂ γ₂)) :
    (interSet n D₁ D₂ α).Finite ∧
      (interSet n D₁ D₂ α).ncard = ∑ c ∈ maxEdgeChains n D₁ D₂ α, chainEdgeProd n D₁ D₂ c :=
  interSet_ncard_eq_aux hn hD₁ hD₂ k α (Nat.sub_le k _) hcond hdisj

/-! ### Theorems 12.3 and 12.4: Countability and Uncountability Criteria -/

private lemma interSet_countable_aux {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) :
    ∀ (m : ℕ) (α : FaceCode k),
      k - faceWeight α ≤ m →
      (∀ β : FaceCode k, structReachEq n D₁ D₂ α β → (interDigit n D₁ D₂ β).card ≤ 1) →
      (interSet n D₁ D₂ α).Countable := by
  intro m
  induction m with
  | zero =>
    intro α hm hle
    have hmax : ¬ ∃ β : FaceCode k, structReach n D₁ D₂ α β := by
      rintro ⟨β, hβ⟩
      have hst := structReach_strict_le hβ
      have hlt := faceWeight_lt_of_strict_le hst.1 hst.2
      have hle_b := faceWeight_le β
      omega
    rw [interSet_eq_fractalCube_of_maximal hn hD₁ hD₂ hmax]
    have hcard := hle α (structReachEq_refl _ _ _)
    rcases Nat.eq_zero_or_pos (interDigit n D₁ D₂ α).card with h0 | hpos
    · have hGe : interDigit n D₁ D₂ α = ∅ := Finset.card_eq_zero.mp h0
      rw [hGe, fractalCube_empty]
      exact Set.countable_empty
    · have h1 : (interDigit n D₁ D₂ α).card = 1 := by omega
      obtain ⟨g, hg⟩ := Finset.card_eq_one.mp h1
      rw [hg, fractalCube_singleton hn g]
      exact Set.countable_singleton _
  | succ m ih =>
    intro α hm hle
    by_cases hne : (interSet n D₁ D₂ α).Nonempty
    · rw [interSet_eq_fractalCube_union_iUnion_digitOp hn hD₁ hD₂ α]
      have hQ_count : (fractalCube n (interDigit n D₁ D₂ α)).Countable := by
        have hcard := hle α (structReachEq_refl _ _ _)
        rcases Nat.eq_zero_or_pos (interDigit n D₁ D₂ α).card with h0 | hpos
        · have hGe : interDigit n D₁ D₂ α = ∅ := Finset.card_eq_zero.mp h0
          rw [hGe, fractalCube_empty]
          exact Set.countable_empty
        · have h1 : (interDigit n D₁ D₂ α).card = 1 := by omega
          obtain ⟨g, hg⟩ := Finset.card_eq_one.mp h1
          rw [hg, fractalCube_singleton hn g]
          exact Set.countable_singleton _
      have hTail_count : (interTail n D₁ D₂ α).Countable := by
        rw [interTail_def]
        refine Set.countable_iUnion fun β ↦ Set.countable_iUnion fun hαβ ↦ ?_
        have hst := structReach_strict_le hαβ
        have hlt := faceWeight_lt_of_strict_le hst.1 hst.2
        have hle_m : k - faceWeight β ≤ m := by have := faceWeight_le β; omega
        have hβ_count : (interSet n D₁ D₂ β).Countable :=
          ih β hle_m fun γ hβγ ↦
            hle γ (structReachEq_trans (structReachEq_of_reach hαβ) hβγ)
        rw [structOp_apply]
        exact (edgeDigit n D₁ D₂ α β).countable_toSet.biUnion fun g _ ↦ hβ_count.image _
      have hdigitOp_count : ∀ {A : Set (EuclideanSpace ℝ (Fin k))}, A.Countable →
          ∀ j : ℕ, ((digitOp n (interDigit n D₁ D₂ α))^[j] A).Countable := by
        intro A hA j
        induction j with
        | zero => simpa using hA
        | succ j ihj =>
          rw [Function.iterate_succ_apply', digitOp_apply]
          exact (interDigit n D₁ D₂ α).countable_toSet.biUnion fun d _ ↦ ihj.image _
      exact hQ_count.union (Set.countable_iUnion (hdigitOp_count hTail_count))
    · have hemp : interSet n D₁ D₂ α = ∅ := not_nonempty_iff_eq_empty.mp hne
      rw [hemp]
      exact Set.countable_empty

/-- Theorem 12.3 (`230823.tex:675`): the set $F_{\bm{\alpha}}$ is countable if for all vertices
$\bm{\beta}$ in $\Gamma_{\bm{\alpha}}$, $\#G_{\bm{\beta}} \le 1$. -/
theorem interSet_countable_of_le_one {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    (α : FaceCode k)
    (hle : ∀ β : FaceCode k, structReachEq n D₁ D₂ α β → (interDigit n D₁ D₂ β).card ≤ 1) :
    (interSet n D₁ D₂ α).Countable :=
  interSet_countable_aux hn hD₁ hD₂ k α (Nat.sub_le k _) hle

/-- Theorem 12.4 (`230823.tex:676`): the set $F_{\bm{\alpha}}$ is uncountable if there exists
a vertex $\bm{\beta}$ in $\Gamma_{\bm{\alpha}}$ such that $\#G_{\bm{\beta}} > 1$. -/
theorem interSet_uncountable_of_two_le {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    {α β : FaceCode k} (hreach : structReachEq n D₁ D₂ α β)
    (hcard : 1 < (interDigit n D₁ D₂ β).card) :
    ¬ (interSet n D₁ D₂ α).Countable := by
  intro hcount
  have hdim0 : dimH (interSet n D₁ D₂ α) = 0 := dimH_countable hcount
  have hnu : 2 ≤ nuDeg n D₁ D₂ α :=
    hcard.trans_le (card_interDigit_le_nuDeg hreach)
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hpos : 0 < dimExp n D₁ D₂ α := by
    rw [dimExp_def]
    exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < nuDeg n D₁ D₂ α)))
      (Real.log_pos hn_gt)
  rw [interSet_dimH hn hD₁ hD₂ α, ENNReal.ofReal_eq_zero] at hdim0
  linarith

end

end Papers.arxiv_2410_03388
