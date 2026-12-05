module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estevão F. Borel, Aldo Procacci, Rémy
   Sanchis, Roger W. C. Silva, "Anisotropic Ising model in d+s dimensions", arXiv:2404.07079
   (v1), https://arxiv.org/abs/2404.07079v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07079.BackboneWeights

/-!
# Planar-Vertical Path Decomposition and Finite-Volume Susceptibility Bound

Decomposition of consistent paths $\omega \in C_{xy}(E_N)$ into planar segments $\omega_1, \dots,
\omega_{n+1}$ separated by $n$ vertical jumps $s_1, \dots, s_n$, factorized
backbone weight bound, and finite-volume susceptibility bound
$$\chi_{\Lambda_N}(J_d, J_s) \le \sum_{n=0}^{|E_N|} (2s \tanh J_s)^n
  (\chi_{\Lambda_N^0}(J_d))^{n+1}.$$

## Main declarations
- `Papers.arxiv_2404_07079.VerticalDir`,
  `Papers.arxiv_2404_07079.verticalStepVec`,
  `Papers.arxiv_2404_07079.card_verticalDir`,
  `Papers.arxiv_2404_07079.canceledPairEdges`,
  `Papers.arxiv_2404_07079.DecompPath`,
  `Papers.arxiv_2404_07079.DecompPath.toList`,
  `Papers.arxiv_2404_07079.DecompPath.decompWeight`,
  `Papers.arxiv_2404_07079.backboneWeight_le_decompWeight`,
  `Papers.arxiv_2404_07079.sum_decompWeight_le`,
  `Papers.arxiv_2404_07079.finiteSusceptibility_le_sum`.

## Source correspondence
In `BPSS-07-04-2024.tex` (`arXiv:2404.07079v1`):
- Section 4 (`\label{ospli}`–`\label{eq:boundchi1}`): decomposition of $\omega$ into planar
  pieces $\omega_k \in C_k$ and $2s$-valued vertical jumps $s_k$, factorized weight bound, GKS
  bound on planar pieces $S_k$, and finite-volume susceptibility
  bound.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2404_07079

open Combinatorics.Grid Finset ProbabilityTheory SimpleGraph

section PathDecomposition

/-- Cardinal direction $\pm e_j$ ($j \in \{0, \dots, s-1\}$, sign $\in \{\pm 1\}$) for a vertical
step in $\mathbb{Z}^s$. -/
@[ext] structure VerticalDir (s : ℕ) : Type where
  /-- Coordinate index $j \in \mathrm{Fin}\ s$. -/
  coord : Fin s
  /-- Sign bit (`true` for $+e_j$, `false` for $-e_j$). -/
  sign : Bool

instance instDecidableEqVerticalDir (s : ℕ) : DecidableEq (VerticalDir s) :=
  fun a b ↦ decidable_of_iff (a.coord = b.coord ∧ a.sign = b.sign)
    ⟨fun ⟨h1, h2⟩ ↦ VerticalDir.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

instance instFintypeVerticalDir (s : ℕ) : Fintype (VerticalDir s) :=
  Fintype.ofEquiv (Fin s × Bool)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun d ↦ (d.coord, d.sign), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- There are $2s$ vertical step directions in $\mathbb{Z}^s$. -/
lemma card_verticalDir (s : ℕ) : Fintype.card (VerticalDir s) = 2 * s := by
  have hcard : Fintype.card (Fin s × Bool) = Fintype.card (VerticalDir s) :=
    Fintype.card_of_bijective
      ⟨fun a b h ↦ Prod.ext (VerticalDir.mk.inj h).1 (VerticalDir.mk.inj h).2,
       fun d ↦ ⟨(d.coord, d.sign), rfl⟩⟩
  rw [← hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Unit displacement vector $\pm e_{\mathrm{coord}} \in \mathbb{Z}^s$ associated to `dir`. -/
def verticalStepVec {s : ℕ} (dir : VerticalDir s) : Fin s → ℤ :=
  fun j ↦ if j = dir.coord then (if dir.sign then 1 else -1) else 0

/-- Every vertical step vector has $\ell_1$ norm $1$. -/
lemma intL1Norm_verticalStepVec {s : ℕ} (dir : VerticalDir s) :
    intL1Norm (verticalStepVec dir) = 1 := by
  rw [intL1Norm_def, Finset.sum_eq_single dir.coord]
  · cases hsign : dir.sign <;> simp [verticalStepVec, hsign]
  · intro j _ hj; simp [verticalStepVec, hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Every vertical step vector is nonzero. -/
lemma verticalStepVec_ne_zero {s : ℕ} (dir : VerticalDir s) : verticalStepVec dir ≠ 0 := by
  intro h0
  have h1 := intL1Norm_verticalStepVec dir
  rw [h0, intL1Norm_zero] at h1
  omega

/-- Every vertical step with $\|t_1 - t_2\|_1 = 1$ equals $t_2 = t_1 + \mathrm{verticalStepVec}\
\mathrm{dir}$ for a unique `dir : VerticalDir s`. -/
lemma exists_verticalStepVec_of_intL1Dist_eq_one {s : ℕ} {t₁ t₂ : Fin s → ℤ}
    (h : intL1Dist t₁ t₂ = 1) : ∃ dir : VerticalDir s, t₂ = t₁ + verticalStepVec dir := by
  rw [intL1Dist_def, intL1Norm_def] at h
  simp only [Pi.sub_apply] at h
  have hex : ∃ j₀ ∈ (Finset.univ : Finset (Fin s)), (t₁ j₀ - t₂ j₀).natAbs ≠ 0 := by
    by_contra hall; push Not at hall
    have hsum0 : ∑ j : Fin s, (t₁ j - t₂ j).natAbs = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hall j hj
    rw [hsum0] at h
    exact absurd h (by decide)
  obtain ⟨j₀, _, hj₀⟩ := hex
  have hle1 : (t₁ j₀ - t₂ j₀).natAbs ≤ 1 := by
    calc (t₁ j₀ - t₂ j₀).natAbs ≤ ∑ j : Fin s, (t₁ j - t₂ j).natAbs :=
          Finset.single_le_sum (f := fun j : Fin s ↦ (t₁ j - t₂ j).natAbs)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
      _ = 1 := h
  have heq1 : (t₁ j₀ - t₂ j₀).natAbs = 1 := by omega
  have hother : ∀ j : Fin s, j ≠ j₀ → t₂ j = t₁ j := by
    intro j hj
    have hle : (t₁ j - t₂ j).natAbs + (t₁ j₀ - t₂ j₀).natAbs ≤
        ∑ i : Fin s, (t₁ i - t₂ i).natAbs :=
      Finset.add_le_sum (f := fun i : Fin s ↦ (t₁ i - t₂ i).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j) (Finset.mem_univ j₀) hj
    rw [h] at hle
    have habs0 : (t₁ j - t₂ j).natAbs = 0 := by omega
    have hsub0 : t₁ j - t₂ j = 0 := Int.natAbs_eq_zero.mp habs0
    omega
  refine ⟨⟨j₀, decide (t₂ j₀ - t₁ j₀ = 1)⟩, funext fun j ↦ ?_⟩
  by_cases hj : j = j₀
  · subst hj
    simp only [Pi.add_apply, verticalStepVec, ↓reduceIte]
    by_cases hpos : t₂ j - t₁ j = 1
    · simp only [hpos, decide_true, ↓reduceIte]; omega
    · have hneg : t₂ j - t₁ j = -1 := by omega
      simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  · simp [verticalStepVec, hj, hother j hj]

/-- Edges in $E_N$ whose endpoints belong to the pair set $C \subseteq \mathrm{Sym2}(\Lambda_N)$. -/
noncomputable def canceledPairEdges {d s N : ℕ} (C : Finset (Sym2 (BoxSite d s N))) :
    Finset (Edge d s N) :=
  Finset.univ.filter fun e ↦ e.ends ∈ C

/-- Definitional unfolding of `canceledPairEdges`. -/
lemma canceledPairEdges_def {d s N : ℕ} (C : Finset (Sym2 (BoxSite d s N))) :
    canceledPairEdges C = Finset.univ.filter fun e ↦ e.ends ∈ C := rfl

@[simp, grind =] lemma canceledPairEdges_empty (d s N : ℕ) :
    canceledPairEdges (∅ : Finset (Sym2 (BoxSite d s N))) = ∅ := by
  ext e; simp [canceledPairEdges_def]

lemma canceledPairEdges_union {d s N : ℕ} (C₁ C₂ : Finset (Sym2 (BoxSite d s N))) :
    canceledPairEdges (C₁ ∪ C₂) = canceledPairEdges C₁ ∪ canceledPairEdges C₂ := by
  ext e; simp [canceledPairEdges_def]

lemma canceledPairEdges_pathCanceled {d s N : ℕ} (ω : List (BoxSite d s N)) :
    canceledPairEdges (pathCanceled ω) = canceledEdges Finset.univ ω := by
  ext e; simp [canceledPairEdges_def, canceledEdges_def]

/-- Vertical hyperplane coordinate $t \in \hat{\Lambda}_N$ of a site $x = (u, t) \in \Lambda_N$. -/
def sliceCoord {d s N : ℕ} (x : BoxSite d s N) : intLInfBall (0 : Fin s → ℤ) N :=
  ⟨x.val.2, (mem_box.mp x.mem).2⟩

/-- Inductive decomposition `\eqref{ospli}` of a consistent path starting at $x$ with $n$ vertical
jumps and prior canceled edge set $C$. -/
inductive DecompPath (d s N : ℕ) :
    ℕ → Finset (Sym2 (BoxSite d s N)) → BoxSite d s N → Type where
  | zero {C : Finset (Sym2 (BoxSite d s N))} {x : BoxSite d s N}
      (u₁ : intLInfBall (0 : Fin d → ℤ) N)
      (ω₁ : List (BoxSite d s N))
      (hω₁ : IsConsistentPath (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C)
        x (sliceSite d (sliceCoord x) u₁) ω₁) :
      DecompPath d s N 0 C x
  | succ {n : ℕ} {C : Finset (Sym2 (BoxSite d s N))} {x : BoxSite d s N}
      (u₁ : intLInfBall (0 : Fin d → ℤ) N)
      (ω₁ : List (BoxSite d s N))
      (hω₁ : IsConsistentPath (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C)
        x (sliceSite d (sliceCoord x) u₁) ω₁)
      (dir : VerticalDir s)
      (ht₁ : x.val.2 + verticalStepVec dir ∈ intLInfBall (0 : Fin s → ℤ) N)
      (hs₁ : s(sliceSite d (sliceCoord x) u₁,
        sliceSite d ⟨x.val.2 + verticalStepVec dir, ht₁⟩ u₁) ∉ C)
      (rest : DecompPath d s N n
        (C ∪ pathCanceled ω₁ ∪
          canceledBy (sliceSite d (sliceCoord x) u₁)
            (sliceSite d ⟨x.val.2 + verticalStepVec dir, ht₁⟩ u₁))
        (sliceSite d ⟨x.val.2 + verticalStepVec dir, ht₁⟩ u₁)) :
      DecompPath d s N (n + 1) C x

/-- One planar segment plus one valid vertical jump at `x` with prior canceled set `C`. -/
structure StepChoice (d s N : ℕ) (C : Finset (Sym2 (BoxSite d s N)))
    (x : BoxSite d s N) : Type where
  /-- Planar endpoint coordinate in $\bar{\Lambda}_N$. -/
  u₁ : intLInfBall (0 : Fin d → ℤ) N
  /-- Planar consistent path segment in the slice of `x`. -/
  ω₁ : {ω₁ : List (BoxSite d s N) //
    IsConsistentPath (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C)
      x (sliceSite d (sliceCoord x) u₁) ω₁}
  /-- Vertical step direction $\pm e_j$. -/
  dir : VerticalDir s
  /-- Proof that the shifted vertical coordinate stays inside $\hat{\Lambda}_N$. -/
  ht₁ : x.val.2 + verticalStepVec dir ∈ intLInfBall (0 : Fin s → ℤ) N
  /-- Proof that the vertical jump edge has not been canceled earlier. -/
  hs₁ : s(sliceSite d (sliceCoord x) u₁,
    sliceSite d ⟨x.val.2 + verticalStepVec dir, ht₁⟩ u₁) ∉ C

end PathDecomposition

end Papers.arxiv_2404_07079

end

public section

namespace Papers.arxiv_2404_07079

open Combinatorics.Grid Finset ProbabilityTheory SimpleGraph

noncomputable instance instFintypeConsistentSub {d s N : ℕ}
    (U : Finset (Edge d s N)) (x y : BoxSite d s N) :
    Fintype {ω : List (BoxSite d s N) // IsConsistentPath U x y ω} :=
  Fintype.ofEquiv {ω : List (BoxSite d s N) // ω ∈ consistentPaths U x y}
    ⟨fun ⟨ω, h⟩ ↦ ⟨ω, mem_consistentPaths.mp h⟩,
     fun ⟨ω, h⟩ ↦ ⟨ω, mem_consistentPaths.mpr h⟩,
     fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

/-- Equivalence decomposing `StepChoice` into a sigma type with a subtype of `VerticalDir s`. -/
def stepChoiceEquiv (d s N : ℕ) (C : Finset (Sym2 (BoxSite d s N)))
    (x : BoxSite d s N) :
    (Σ (u₁ : intLInfBall (0 : Fin d → ℤ) N)
       (_ : {ω₁ : List (BoxSite d s N) //
         IsConsistentPath (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C)
           x (sliceSite d (sliceCoord x) u₁) ω₁}),
       { dir : VerticalDir s //
         ∃ ht₁ : x.val.2 + verticalStepVec dir ∈ intLInfBall (0 : Fin s → ℤ) N,
           s(sliceSite d (sliceCoord x) u₁,
             sliceSite d ⟨x.val.2 + verticalStepVec dir, ht₁⟩ u₁) ∉ C }) ≃
      StepChoice d s N C x :=
  ⟨fun ⟨u₁, ω₁, ⟨dir, h⟩⟩ ↦ ⟨u₁, ω₁, dir, h.1, h.2⟩,
   fun sc ↦ ⟨sc.u₁, sc.ω₁, ⟨sc.dir, sc.ht₁, sc.hs₁⟩⟩,
   fun ⟨_, _, ⟨_, _⟩⟩ ↦ rfl,
   fun ⟨_, _, _, _, _⟩ ↦ rfl⟩

noncomputable instance instFintypeStepChoice (d s N : ℕ)
    (C : Finset (Sym2 (BoxSite d s N))) (x : BoxSite d s N) :
    Fintype (StepChoice d s N C x) :=
  Fintype.ofEquiv _ (stepChoiceEquiv d s N C x)

/-- Equivalence between `DecompPath d s N 0 C x` and planar consistent path pairs. -/
def decompPathZeroEquiv (d s N : ℕ) (C : Finset (Sym2 (BoxSite d s N)))
    (x : BoxSite d s N) :
    (Σ (u₁ : intLInfBall (0 : Fin d → ℤ) N),
      {ω₁ : List (BoxSite d s N) //
        IsConsistentPath (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C)
          x (sliceSite d (sliceCoord x) u₁) ω₁}) ≃
      DecompPath d s N 0 C x :=
  ⟨fun ⟨u₁, ⟨ω₁, hω₁⟩⟩ ↦ DecompPath.zero u₁ ω₁ hω₁,
   fun | DecompPath.zero u₁ ω₁ hω₁ => ⟨u₁, ⟨ω₁, hω₁⟩⟩,
   fun ⟨_, ⟨_, _⟩⟩ ↦ rfl,
   fun | DecompPath.zero _ _ _ => rfl⟩

/-- Equivalence between `DecompPath d s N (n + 1) C x` and `(StepChoice, DecompPath n)` pairs. -/
def decompPathSuccEquiv (d s N n : ℕ) (C : Finset (Sym2 (BoxSite d s N)))
    (x : BoxSite d s N) :
    (Σ sc : StepChoice d s N C x,
      DecompPath d s N n
        (C ∪ pathCanceled sc.ω₁.1 ∪
          canceledBy (sliceSite d (sliceCoord x) sc.u₁)
            (sliceSite d ⟨x.val.2 + verticalStepVec sc.dir, sc.ht₁⟩ sc.u₁))
        (sliceSite d ⟨x.val.2 + verticalStepVec sc.dir, sc.ht₁⟩ sc.u₁)) ≃
      DecompPath d s N (n + 1) C x :=
  ⟨fun ⟨sc, rest⟩ ↦ DecompPath.succ sc.u₁ sc.ω₁.1 sc.ω₁.2 sc.dir sc.ht₁ sc.hs₁ rest,
   fun | DecompPath.succ u₁ ω₁ hω₁ dir ht₁ hs₁ rest =>
         ⟨⟨u₁, ⟨ω₁, hω₁⟩, dir, ht₁, hs₁⟩, rest⟩,
   fun ⟨⟨_, ⟨_, _⟩, _, _, _⟩, _⟩ ↦ rfl, fun | DecompPath.succ _ _ _ _ _ _ _ => rfl⟩

noncomputable instance instFintypeDecompPath (d s N : ℕ) :
    ∀ (n : ℕ) (C : Finset (Sym2 (BoxSite d s N))) (x : BoxSite d s N),
      Fintype (DecompPath d s N n C x)
  | 0, C, x => Fintype.ofEquiv _ (decompPathZeroEquiv d s N C x)
  | n + 1, C, x =>
    let _ := instFintypeDecompPath d s N n
    Fintype.ofEquiv _ (decompPathSuccEquiv d s N n C x)

end Papers.arxiv_2404_07079

end

@[expose] public section

namespace Papers.arxiv_2404_07079

open Combinatorics.Grid Finset ProbabilityTheory SimpleGraph

section PathDecompositionTheorems

/-- Reconstructed vertex list of a decomposed path `dp`. -/
noncomputable def DecompPath.toList {d s N : ℕ} :
    ∀ {n : ℕ} {C : Finset (Sym2 (BoxSite d s N))} {x : BoxSite d s N},
      DecompPath d s N n C x → List (BoxSite d s N)
  | 0, _, _, DecompPath.zero _ ω₁ _ => ω₁
  | _ + 1, _, _, DecompPath.succ _ ω₁ _ _ _ _ rest => ω₁ ++ rest.toList

/-- Factorized planar-vertical upper bound weight of a decomposed
path `dp`. -/
noncomputable def DecompPath.decompWeight {d s N : ℕ} (J_d J_s : ℝ) :
    ∀ {n : ℕ} {C : Finset (Sym2 (BoxSite d s N))} {x : BoxSite d s N},
      DecompPath d s N n C x → ℝ
  | 0, C, x, DecompPath.zero _ ω₁ _ =>
      backboneWeight (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) J_d 0 ω₁
  | _ + 1, C, x, DecompPath.succ _ ω₁ _ _ _ _ rest =>
      backboneWeight (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) J_d 0 ω₁ *
        Real.tanh J_s * rest.decompWeight J_d J_s

private lemma sliceCoord_eq_of_isConsistentPath_slice {d s N : ℕ}
    {t : intLInfBall (0 : Fin s → ℤ) N} {C : Finset (Edge d s N)}
    {x y : BoxSite d s N} {ω : List (BoxSite d s N)}
    (hω : IsConsistentPath (sliceEdges d s N t \ C) x y ω) (hx : x.val.2 = t.1) :
    ∀ v ∈ ω, v.val.2 = t.1 := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  induction i with
  | zero =>
    cases ω with
    | nil => simp at hi
    | cons a tl =>
      have ha : a = x := Option.some.inj hω.1
      simpa [ha] using hx
  | succ i' ih =>
    have hstep := (hω.2.2.2 i' hi).1
    obtain ⟨e, heS, heeq⟩ := mem_edgePairSet.mp hstep
    have heslice : e ∈ sliceEdges d s N t := (Finset.mem_sdiff.mp heS).1
    have hvmem : ω[i' + 1] ∈ e.ends := by
      rw [heeq]; exact Sym2.mem_mk_right _ _
    exact mem_sliceVertices.mp (mem_sliceEdges.mp heslice _ hvmem)

private lemma decompPath_toList_head? {d s N : ℕ} :
    ∀ {n : ℕ} {C : Finset (Sym2 (BoxSite d s N))} {x : BoxSite d s N}
      (dp : DecompPath d s N n C x), dp.toList.head? = some x
  | 0, _, _, DecompPath.zero _ _ hω₁ => hω₁.1
  | _ + 1, _, _, DecompPath.succ _ ω₁ hω₁ _ _ _ _ => by
    have hh := hω₁.1
    cases ω₁ with
    | nil => simp at hh
    | cons a tl => simpa [DecompPath.toList] using hh

private lemma decompPath_toList_ne_nil {d s N : ℕ} {n : ℕ}
    {C : Finset (Sym2 (BoxSite d s N))} {x : BoxSite d s N}
    (dp : DecompPath d s N n C x) : dp.toList ≠ [] := by
  intro hnil; have h := decompPath_toList_head? dp; simp [hnil] at h

private lemma head_mem_decompPath_toList {d s N : ℕ} {n : ℕ}
    {C : Finset (Sym2 (BoxSite d s N))} {x : BoxSite d s N}
    (dp : DecompPath d s N n C x) : x ∈ dp.toList := by
  have hh := decompPath_toList_head? dp
  have hpos := List.length_pos_of_ne_nil (decompPath_toList_ne_nil dp)
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, Option.some.injEq] at hh
  have hmem := List.getElem_mem hpos
  rwa [hh] at hmem

private lemma decompPath_toList_inj_aux {d s N : ℕ} :
    ∀ {n₁ n₂ : ℕ} {C : Finset (Sym2 (BoxSite d s N))} {x : BoxSite d s N}
      (dp₁ : DecompPath d s N n₁ C x) (dp₂ : DecompPath d s N n₂ C x),
      dp₁.toList = dp₂.toList → n₁ = n₂ ∧ HEq dp₁ dp₂
  | 0, 0, _, _, DecompPath.zero u₁ ω₁ hω₁, DecompPath.zero u₂ ω₂ hω₂, hlist => by
    simp only [DecompPath.toList] at hlist
    subst hlist
    have hl1 := hω₁.2.1
    have hl2 := hω₂.2.1
    rw [hl1, Option.some.injEq] at hl2
    have hu : u₁ = u₂ := Subtype.ext (congrArg (fun z : BoxSite d s N ↦ z.val.1) hl2)
    subst hu
    exact ⟨rfl, HEq.rfl⟩
  | 0, _ + 1, C, x, DecompPath.zero u₁ ω₁ hω₁,
      DecompPath.succ u₂ ω₂ hω₂ dir ht₁ _ rest, hlist => by
    exfalso
    simp only [DecompPath.toList] at hlist
    have hx' : sliceSite d ⟨x.val.2 + verticalStepVec dir, ht₁⟩ u₂ ∈ ω₂ ++ rest.toList :=
      List.mem_append_right ω₂ (head_mem_decompPath_toList rest)
    rw [← hlist] at hx'
    have hsame := sliceCoord_eq_of_isConsistentPath_slice hω₁ rfl _ hx'
    simp only [sliceSite_val, sliceCoord] at hsame
    have h0 : verticalStepVec dir = 0 := by
      ext j; have hj := congrFun hsame j; simp only [Pi.add_apply] at hj
      change verticalStepVec dir j = 0; omega
    exact verticalStepVec_ne_zero dir h0
  | _ + 1, 0, C, x, DecompPath.succ u₁ ω₁ hω₁ dir ht₁ _ rest,
      DecompPath.zero u₂ ω₂ hω₂, hlist => by
    exfalso
    simp only [DecompPath.toList] at hlist
    have hx' : sliceSite d ⟨x.val.2 + verticalStepVec dir, ht₁⟩ u₁ ∈ ω₁ ++ rest.toList :=
      List.mem_append_right ω₁ (head_mem_decompPath_toList rest)
    rw [hlist] at hx'
    have hsame := sliceCoord_eq_of_isConsistentPath_slice hω₂ rfl _ hx'
    simp only [sliceSite_val, sliceCoord] at hsame
    have h0 : verticalStepVec dir = 0 := by
      ext j; have hj := congrFun hsame j; simp only [Pi.add_apply] at hj
      change verticalStepVec dir j = 0; omega
    exact verticalStepVec_ne_zero dir h0
  | _ + 1, _ + 1, C, x, DecompPath.succ u₁ ω₁ hω₁ dir₁ ht₁ hs₁ rest₁,
      DecompPath.succ u₂ ω₂ hω₂ dir₂ ht₂ hs₂ rest₂, hlist => by
    simp only [DecompPath.toList] at hlist
    have hlen_eq : ω₁.length = ω₂.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpos1 := List.length_pos_of_ne_nil (decompPath_toList_ne_nil rest₁)
        have h1 := congrArg (fun l ↦ l[ω₁.length]?) hlist
        rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_eq_getElem hpos1,
          List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, Option.some.injEq] at h1
        have hmem : rest₁.toList[0]'hpos1 ∈ ω₂ := by
          have hm := List.getElem_mem hlt
          rwa [← h1] at hm
        have hhead_eq : rest₁.toList[0]'hpos1 =
            sliceSite d ⟨x.val.2 + verticalStepVec dir₁, ht₁⟩ u₁ := by
          have hh := decompPath_toList_head? rest₁
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos1, Option.some.injEq] at hh
          exact hh
        rw [hhead_eq] at hmem
        have hsame := sliceCoord_eq_of_isConsistentPath_slice hω₂ rfl _ hmem
        simp only [sliceSite_val, sliceCoord] at hsame
        have h0 : verticalStepVec dir₁ = 0 := by
          ext j; have hj := congrFun hsame j; simp only [Pi.add_apply] at hj
          change verticalStepVec dir₁ j = 0; omega
        exact verticalStepVec_ne_zero dir₁ h0
      · have hpos2 := List.length_pos_of_ne_nil (decompPath_toList_ne_nil rest₂)
        have h1 := congrArg (fun l ↦ l[ω₂.length]?) hlist
        rw [List.getElem?_append_left hgt, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_eq_getElem hpos2, List.getElem?_eq_getElem hgt, Option.some.injEq] at h1
        have hmem : rest₂.toList[0]'hpos2 ∈ ω₁ := by
          have hm := List.getElem_mem hgt
          rwa [h1] at hm
        have hhead_eq : rest₂.toList[0]'hpos2 =
            sliceSite d ⟨x.val.2 + verticalStepVec dir₂, ht₂⟩ u₂ := by
          have hh := decompPath_toList_head? rest₂
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos2, Option.some.injEq] at hh
          exact hh
        rw [hhead_eq] at hmem
        have hsame := sliceCoord_eq_of_isConsistentPath_slice hω₁ rfl _ hmem
        simp only [sliceSite_val, sliceCoord] at hsame
        have h0 : verticalStepVec dir₂ = 0 := by
          ext j; have hj := congrFun hsame j; simp only [Pi.add_apply] at hj
          change verticalStepVec dir₂ j = 0; omega
        exact verticalStepVec_ne_zero dir₂ h0
    have hω_eq : ω₁ = ω₂ := by
      have h1 := congrArg (List.take ω₁.length) hlist
      rw [List.take_left, hlen_eq, List.take_left] at h1
      exact h1
    have hrest_eq : rest₁.toList = rest₂.toList := by
      have h1 := congrArg (List.drop ω₁.length) hlist
      rw [List.drop_left, hlen_eq, List.drop_left] at h1
      exact h1
    subst hω_eq
    have hl1 := hω₁.2.1
    have hl2 := hω₂.2.1
    rw [hl1, Option.some.injEq] at hl2
    have hu : u₁ = u₂ := Subtype.ext (congrArg (fun z : BoxSite d s N ↦ z.val.1) hl2)
    subst hu
    have hhd : rest₁.toList.head? = rest₂.toList.head? := congrArg List.head? hrest_eq
    rw [decompPath_toList_head? rest₁, decompPath_toList_head? rest₂, Option.some.injEq] at hhd
    have hvec : verticalStepVec dir₁ = verticalStepVec dir₂ := by
      have h2 := congrArg (fun z : BoxSite d s N ↦ z.val.2) hhd
      simp only [sliceSite_val] at h2
      ext j; have hj := congrFun h2 j; simp only [Pi.add_apply] at hj; omega
    have hcoord : dir₁.coord = dir₂.coord := by
      by_contra hne
      have h1 := congrFun hvec dir₁.coord
      simp only [verticalStepVec, ↓reduceIte, hne] at h1
      cases hs1 : dir₁.sign <;> simp [hs1] at h1
    have hdir : dir₁ = dir₂ := by
      apply VerticalDir.ext hcoord
      have h1 := congrFun hvec dir₁.coord
      simp only [verticalStepVec, ↓reduceIte, hcoord] at h1
      cases hs1 : dir₁.sign <;> cases hs2 : dir₂.sign <;> simp [hs1, hs2] at h1 ⊢
    subst hdir
    obtain ⟨hn, hrest_heq⟩ := decompPath_toList_inj_aux rest₁ rest₂ hrest_eq
    subst hn
    cases hrest_heq
    exact ⟨rfl, HEq.rfl⟩

/-- Injectivity of `DecompPath.toList` across all jump counts $n \le |E_N|$. -/
theorem decompPath_toList_injective (d s N : ℕ) (x : BoxSite d s N) :
    Function.Injective fun p : Σ n : Fin (Fintype.card (Edge d s N) + 1),
      DecompPath d s N n.1 ∅ x ↦ p.2.toList := by
  rintro ⟨⟨n₁, hn₁⟩, dp₁⟩ ⟨⟨n₂, hn₂⟩, dp₂⟩ hlist
  obtain ⟨hn, hdp⟩ := decompPath_toList_inj_aux dp₁ dp₂ hlist
  subst hn
  cases hdp
  rfl

private lemma decompPath_toList_length_ge {d s N : ℕ} :
    ∀ {n : ℕ} {C : Finset (Sym2 (BoxSite d s N))} {x : BoxSite d s N}
      (dp : DecompPath d s N n C x), n + 1 ≤ dp.toList.length
  | 0, _, _, DecompPath.zero _ ω₁ hω₁ => by
    have hh := hω₁.1
    cases ω₁ with
    | nil => simp at hh
    | cons _ _ => simp [DecompPath.toList]
  | _ + 1, _, _, DecompPath.succ _ ω₁ hω₁ _ _ _ rest => by
    have hh := hω₁.1
    have ih := decompPath_toList_length_ge rest
    cases ω₁ with
    | nil => simp at hh
    | cons _ _ =>
      simp only [DecompPath.toList, List.cons_append, List.length_cons, List.length_append]
      omega

private lemma exists_first_vertical_step {d s N : ℕ} (ω : List (BoxSite d s N))
    (hnot : ¬ ∀ (k : ℕ) (hk : k + 1 < ω.length), ω[k].val.2 = ω[k + 1].val.2) :
    ∃ (k : ℕ) (hk : k + 1 < ω.length), ω[k].val.2 ≠ ω[k + 1].val.2 ∧
      ∀ j < k, ∀ (hj : j + 1 < ω.length), ω[j].val.2 = ω[j + 1].val.2 := by
  classical
  push Not at hnot
  let P : ℕ → Prop := fun k ↦ ∃ hk : k + 1 < ω.length, ω[k].val.2 ≠ ω[k + 1].val.2
  have hex : ∃ k : ℕ, P k := hnot
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj hj_lt ↦ ?_⟩
  by_contra hne
  exact Nat.find_min hex hj ⟨hj_lt, hne⟩

private lemma isConsistentPath_take_slice {d s N : ℕ}
    {C : Finset (Sym2 (BoxSite d s N))} {x y : BoxSite d s N} {ω : List (BoxSite d s N)}
    (hω : IsConsistentPath (Finset.univ \ canceledPairEdges C) x y ω)
    {k : ℕ} (hk_lt : k + 1 < ω.length)
    (hverts_take : ∀ (i : ℕ) (hi : i < ω.length), i ≤ k → ω[i].val.2 = (sliceCoord x).1)
    {u₁ : intLInfBall (0 : Fin d → ℤ) N}
    (hz₁_eq : sliceSite d (sliceCoord x) u₁ = ω[k]'(by omega))
    (hvert_k : (ω[k + 1]).val.1 = (ω[k]'(by omega)).val.1) :
    IsConsistentPath (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C)
      x (sliceSite d (sliceCoord x) u₁) (ω.take (k + 1)) := by
  have hlen : (ω.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases ω with
    | nil => simp at hk_lt
    | cons a tl => simpa using hω.1
  · rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)),
      List.getLast_eq_getElem]
    have h1 : (ω.take (k + 1))[(ω.take (k + 1)).length - 1]'(by omega) =
        ω[(ω.take (k + 1)).length - 1]'(by omega) := List.getElem_take
    rw [h1]
    have hidx : (ω.take (k + 1)).length - 1 = k := by omega
    simp only [hidx, hz₁_eq]
  · intro i hi
    have hget_i : (ω.take (k + 1))[i]'(by omega) = ω[i]'(by omega) := List.getElem_take
    rw [hget_i]
    intro heq
    have hi_eq : ω[i]'(by omega) = ω[k]'(by omega) := heq.trans hz₁_eq
    have hplan_i : (ω[i + 1]).val.1 ≠ (ω[k]'(by omega)).val.1 := by
      intro hsame_u
      obtain ⟨e, _, heeq⟩ := mem_edgePairSet.mp (hω.2.2.2 i (by omega)).1
      have hadj : anisoAdj (ω[i]'(by omega)).val (ω[i + 1]).val := by
        have h := e.adj; rwa [heeq] at h
      rw [hi_eq] at hadj
      rcases (anisoAdj_iff (ω[k]'(by omega)).val (ω[i + 1]).val).mp hadj with
        ⟨hsame_t, _⟩ | ⟨_, hv_dist⟩
      · have heq_site : ω[k]'(by omega) = ω[i + 1] :=
          BoxSite.ext (Prod.ext hsame_u.symm hsame_t)
        have hself : e.ends.IsDiag := by
          rw [heeq, Sym2.mk_isDiag_iff, hi_eq, heq_site]
        exact not_isDiag_edgeEnds e hself
      · have ht1 := hverts_take (i + 1) (by omega) (by omega)
        have htk := hverts_take k (by omega) le_rfl
        rw [intL1Dist_def, htk, ht1, sub_self, intL1Norm_zero] at hv_dist
        omega
    have hlt_ord : stepOrder (ω[k]'(by omega)) (ω[k + 1]) <
        stepOrder (ω[k]'(by omega)) (ω[i + 1]) :=
      stepOrder_lt_of_vertical_of_planar hvert_k hplan_i
    apply (hω.2.2.2 k hk_lt).2
    rw [mem_pathCanceled_iff]
    refine ⟨i, by rw [hlen]; omega, ?_⟩
    have hget_i1 : (ω.take (k + 1))[i + 1]'(by omega) = ω[i + 1]'(by omega) := List.getElem_take
    rw [hget_i, hget_i1, hi_eq]
    exact mem_canceledBy.mpr ⟨ω[k + 1], rfl, hlt_ord.le⟩
  · intro j hj
    have hget_j : (ω.take (k + 1))[j]'(by omega) = ω[j]'(by omega) := List.getElem_take
    have hget_j1 : (ω.take (k + 1))[j + 1]'(by omega) = ω[j + 1]'(by omega) := List.getElem_take
    have htake_j : (ω.take (k + 1)).take (j + 1) = ω.take (j + 1) := by
      rw [List.take_take, Nat.min_eq_left (by rw [hlen] at hj; omega)]
    rw [hget_j, hget_j1, htake_j]
    refine ⟨?_, (hω.2.2.2 j (by omega)).2⟩
    obtain ⟨e, heS, heeq⟩ := mem_edgePairSet.mp (hω.2.2.2 j (by omega)).1
    refine mem_edgePairSet.mpr ⟨e, Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp heS).2⟩, heeq⟩
    rw [mem_sliceEdges]; intro z hz; rw [heeq, Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact mem_sliceVertices.mpr (hverts_take j (by omega) (by omega))
    · exact mem_sliceVertices.mpr (hverts_take (j + 1) (by omega) (by omega))

private lemma isConsistentPath_drop_canceled {d s N : ℕ}
    {C : Finset (Sym2 (BoxSite d s N))} {x y : BoxSite d s N} {ω : List (BoxSite d s N)}
    (hω : IsConsistentPath (Finset.univ \ canceledPairEdges C) x y ω)
    {k : ℕ} (hk_lt : k + 1 < ω.length) :
    IsConsistentPath
      (Finset.univ \ canceledPairEdges
        (C ∪ pathCanceled (ω.take (k + 1)) ∪ canceledBy (ω[k]'(by omega)) (ω[k + 1])))
      (ω[k + 1]) y (ω.drop (k + 1)) := by
  have hlen : (ω.drop (k + 1)).length = ω.length - (k + 1) := List.length_drop
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.head?_drop, List.getElem?_eq_getElem hk_lt]
  · have hlast := hω.2.1
    rw [← List.take_append_drop (k + 1) ω] at hlast
    have hne2 : ω.drop (k + 1) ≠ [] := by
      intro hnil; have hl := congrArg List.length hnil; simp [hlen] at hl; omega
    rwa [List.getLast?_append_of_ne_nil _ hne2] at hlast
  · intro i hi
    rw [hlen] at hi
    simp only [List.getElem_drop]
    exact hω.2.2.1 (k + 1 + i) (by omega)
  · intro j hj
    rw [hlen] at hj
    simp only [List.getElem_drop]
    have hstep_orig := hω.2.2.2 (k + 1 + j) (by omega)
    obtain ⟨e, heS, heeq⟩ := mem_edgePairSet.mp hstep_orig.1
    have hnot_pref : s(ω[k + 1 + j], ω[k + 1 + j + 1]) ∉
        pathCanceled (ω.take (k + 1 + j + 1)) := hstep_orig.2
    have hnot_C' : s(ω[k + 1 + j], ω[k + 1 + j + 1]) ∉
        (C ∪ pathCanceled (ω.take (k + 1)) ∪ canceledBy (ω[k]'(by omega)) (ω[k + 1])) := by
      simp only [Finset.mem_union]
      rintro ((hc | hc1) | hcb)
      · exact (Finset.mem_sdiff.mp heS).2 (by simp [canceledPairEdges_def, heeq, hc])
      · apply hnot_pref
        obtain ⟨i, hi, hbi⟩ := (mem_pathCanceled_iff (ω.take (k + 1)) _).mp hc1
        rw [List.length_take_of_le (by omega)] at hi
        simp only [List.getElem_take] at hbi
        exact (mem_pathCanceled_iff _ _).mpr ⟨i, by simp [List.length_take]; omega, by
          simp only [List.getElem_take]; exact hbi⟩
      · apply hnot_pref
        exact (mem_pathCanceled_iff _ _).mpr ⟨k, by simp [List.length_take]; omega, by
          simp only [List.getElem_take]; exact hcb⟩
    refine ⟨mem_edgePairSet.mpr ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, fun hc ↦
      hnot_C' (heeq ▸ (Finset.mem_filter.mp hc).2)⟩, heeq⟩, fun hc2 ↦ hnot_pref ?_⟩
    obtain ⟨i, hi, hbi⟩ := (mem_pathCanceled_iff ((ω.drop (k + 1)).take (j + 1)) _).mp hc2
    simp only [List.length_take, List.length_drop, List.getElem_take, List.getElem_drop] at hi hbi
    have hidx2 : k + 1 + (j + 1) = k + 1 + j + 1 := by omega
    simp only [hidx2] at hbi
    exact (mem_pathCanceled_iff _ _).mpr ⟨k + 1 + i, by simp [List.length_take]; omega, by
      simp only [List.getElem_take]; exact hbi⟩

private lemma exists_decompPath_aux {d s N : ℕ} :
    ∀ (L : ℕ) (C : Finset (Sym2 (BoxSite d s N))) (x y : BoxSite d s N)
      (ω : List (BoxSite d s N)),
      ω.length = L →
      IsConsistentPath (Finset.univ \ canceledPairEdges C) x y ω →
      ∃ (n : ℕ) (dp : DecompPath d s N n C x), dp.toList = ω := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro C x y ω hlen hω
    by_cases hall_planar : ∀ (k : ℕ) (hk : k + 1 < ω.length), ω[k].val.2 = ω[k + 1].val.2
    · have hverts_slice : ∀ (i : ℕ) (hi : i < ω.length), ω[i].val.2 = (sliceCoord x).1 := by
        intro i hi
        induction i with
        | zero =>
          cases ω with
          | nil => simp at hi
          | cons a tl =>
            have ha : a = x := Option.some.inj hω.1
            simp [ha, sliceCoord]
        | succ i' ihv =>
          exact (ihv (by omega)).symm.trans (hall_planar i' hi) |>.symm
      have hy_slice : y.val.2 = (sliceCoord x).1 := by
        have hpos : 0 < ω.length := by cases ω <;> simp_all [isConsistentPath_def]
        have hlast := hω.2.1
        rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hpos), Option.some.injEq,
          List.getLast_eq_getElem] at hlast
        rw [← hlast]; exact hverts_slice (ω.length - 1) (Nat.sub_lt hpos Nat.one_pos)
      let u₁ : intLInfBall (0 : Fin d → ℤ) N := ⟨y.val.1, (mem_box.mp y.mem).1⟩
      have hy_eq : sliceSite d (sliceCoord x) u₁ = y := BoxSite.ext (Prod.ext rfl hy_slice.symm)
      have hω_slice : IsConsistentPath (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C)
          x (sliceSite d (sliceCoord x) u₁) ω := by
        rw [hy_eq]
        refine ⟨hω.1, hω.2.1, hω.2.2.1, fun k hk ↦ ⟨?_, (hω.2.2.2 k hk).2⟩⟩
        obtain ⟨e, heS, heeq⟩ := mem_edgePairSet.mp (hω.2.2.2 k hk).1
        refine mem_edgePairSet.mpr ⟨e, Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp heS).2⟩, heeq⟩
        rw [mem_sliceEdges]
        intro z hz
        rw [heeq, Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact mem_sliceVertices.mpr (hverts_slice k (by omega))
        · exact mem_sliceVertices.mpr (hverts_slice (k + 1) hk)
      exact ⟨0, DecompPath.zero u₁ ω hω_slice, rfl⟩
    · obtain ⟨k, hk_lt, hk_ne, hk_min⟩ := exists_first_vertical_step ω hall_planar
      have hverts_take : ∀ (i : ℕ) (hi : i < ω.length), i ≤ k → ω[i].val.2 = (sliceCoord x).1 := by
        intro i hi hik
        induction i with
        | zero =>
          cases ω with
          | nil => simp at hk_lt
          | cons a tl =>
            have ha : a = x := Option.some.inj hω.1
            simp [ha, sliceCoord]
        | succ i' ihv =>
          exact (ihv (by omega) (by omega)).symm.trans (hk_min i' (by omega) hi) |>.symm
      have hz₁_slice : (ω[k]'(by omega)).val.2 = (sliceCoord x).1 := hverts_take k (by omega) le_rfl
      let u₁ : intLInfBall (0 : Fin d → ℤ) N :=
        ⟨(ω[k]'(by omega)).val.1, (mem_box.mp (ω[k]'(by omega)).mem).1⟩
      have hz₁_eq : sliceSite d (sliceCoord x) u₁ = ω[k]'(by omega) :=
        BoxSite.ext (Prod.ext rfl hz₁_slice.symm)
      obtain ⟨e_vert, he_vertS, he_vert_eq⟩ := mem_edgePairSet.mp (hω.2.2.2 k hk_lt).1
      have hadj_vert : anisoAdj (ω[k]'(by omega)).val (ω[k + 1]).val := by
        have hadj := e_vert.adj
        rw [he_vert_eq] at hadj
        exact hadj
      rcases (anisoAdj_iff (ω[k]'(by omega)).val (ω[k + 1]).val).mp hadj_vert with
        ⟨h_same, _⟩ | ⟨hu_eq, hv_dist⟩
      · exact (hk_ne h_same).elim
      · obtain ⟨dir, hdir_eq⟩ := exists_verticalStepVec_of_intL1Dist_eq_one hv_dist
        have hx_vert_eq : x.val.2 + verticalStepVec dir = (ω[k + 1]).val.2 := by
          rw [hdir_eq, hz₁_slice]; rfl
        have ht₁ : x.val.2 + verticalStepVec dir ∈ intLInfBall (0 : Fin s → ℤ) N := by
          rw [hx_vert_eq]; exact (mem_box.mp (ω[k + 1]).mem).2
        have hx'_eq : sliceSite d ⟨x.val.2 + verticalStepVec dir, ht₁⟩ u₁ = ω[k + 1] := by
          apply BoxSite.ext; apply Prod.ext
          · exact hu_eq
          · exact hx_vert_eq
        have hs₁_not_C : s(sliceSite d (sliceCoord x) u₁,
            sliceSite d ⟨x.val.2 + verticalStepVec dir, ht₁⟩ u₁) ∉ C := by
          rw [hz₁_eq, hx'_eq, ← he_vert_eq]
          intro hc
          exact (Finset.mem_sdiff.mp he_vertS).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        have hω₁_mem := isConsistentPath_take_slice hω hk_lt hverts_take hz₁_eq hu_eq.symm
        have hω₂_mem := isConsistentPath_drop_canceled hω hk_lt
        rw [← hz₁_eq, ← hx'_eq] at hω₂_mem
        obtain ⟨m, rest, hrest_eq⟩ := ih (ω.length - (k + 1)) (by omega)
          (C ∪ pathCanceled (ω.take (k + 1)) ∪
            canceledBy (sliceSite d (sliceCoord x) u₁)
              (sliceSite d ⟨x.val.2 + verticalStepVec dir, ht₁⟩ u₁))
          (sliceSite d ⟨x.val.2 + verticalStepVec dir, ht₁⟩ u₁) y (ω.drop (k + 1))
          List.length_drop hω₂_mem
        refine ⟨m + 1, DecompPath.succ u₁ (ω.take (k + 1)) hω₁_mem dir ht₁ hs₁_not_C rest, ?_⟩
        simp only [DecompPath.toList, hrest_eq]
        exact List.take_append_drop (k + 1) ω

/-- Every consistent path $\omega \in C_{xy}(E_N)$ admits a decomposed representative
`dp : DecompPath d s N n ∅ x` with $n \le |E_N|$ and `dp.toList = ω`. -/
theorem exists_decompPath_of_isConsistentPath {d s N : ℕ} {x y : BoxSite d s N}
    {ω : List (BoxSite d s N)} (hω : ω ∈ consistentPaths Finset.univ x y) :
    ∃ p : Σ n : Fin (Fintype.card (Edge d s N) + 1), DecompPath d s N n.1 ∅ x,
      p.2.toList = ω := by
  have hω' : IsConsistentPath (Finset.univ \ canceledPairEdges ∅) x y ω := by
    simpa [mem_consistentPaths] using hω
  obtain ⟨n, dp, hdp⟩ := exists_decompPath_aux ω.length ∅ x y ω rfl hω'
  have hlen := length_le_of_isConsistentPath (mem_consistentPaths.mp hω)
  rw [Finset.card_univ] at hlen
  have hge := decompPath_toList_length_ge dp
  rw [hdp] at hge
  exact ⟨⟨⟨n, by omega⟩, dp⟩, hdp⟩

private lemma anisoCoupling_zero_eq_on_slice {d s N : ℕ} {t : intLInfBall (0 : Fin s → ℤ) N}
    {J_d J_s : ℝ} {e : Edge d s N} (he : e ∈ sliceEdges d s N t) :
    anisoCoupling J_d 0 e = anisoCoupling J_d J_s e := by
  have hp := isPlanar_of_mem_sliceEdges he
  rw [anisoCoupling_of_isPlanar J_d 0 hp, anisoCoupling_of_isPlanar J_d J_s hp]

private lemma backboneWeight_slice_eq_zero_Js {d s N : ℕ} {t : intLInfBall (0 : Fin s → ℤ) N}
    {W : Finset (Edge d s N)} (hW : W ⊆ sliceEdges d s N t) (J_d J_s : ℝ)
    (ω : List (BoxSite d s N)) :
    backboneWeight W J_d J_s ω = backboneWeight W J_d 0 ω := by
  have hrestrict : restrictCoupling (anisoCoupling J_d J_s) W =
      restrictCoupling (anisoCoupling J_d 0) W := by
    ext e; simp only [restrictCoupling_def]
    split_ifs with heW
    · exact (anisoCoupling_zero_eq_on_slice (J_d := J_d) (J_s := J_s) (hW heW)).symm
    · rfl
  have hwt : subCurrentWeight W J_d J_s = subCurrentWeight W J_d 0 :=
    funext fun η ↦ by rw [subCurrentWeight_def, subCurrentWeight_def, hrestrict]
  simp only [backboneWeight_def, subCurrentPartition_def, hrestrict, hwt]
  congr 2
  refine Finset.prod_congr rfl fun e he ↦ ?_
  exact congrArg Real.tanh
    (anisoCoupling_zero_eq_on_slice (J_d := J_d) (J_s := J_s) (hW (usedEdges_subset W ω he))).symm

private lemma pathEdges_append_tail_aux {d s N : ℕ} :
    ∀ (ω₁ ω₂ : List (BoxSite d s N)), ω₁ ≠ [] → ω₂ ≠ [] →
      ω₁.getLast? = ω₂.head? →
      pathEdges (ω₁ ++ ω₂.tail) = pathEdges ω₁ ++ pathEdges ω₂
  | [], _, h1, _, _ => (h1 rfl).elim
  | _, [], _, h2, _ => (h2 rfl).elim
  | [a], b :: tl, _, _, hlink => by
    simp only [List.getLast?_singleton, List.head?_cons, Option.some.injEq] at hlink
    subst hlink; simp [pathEdges_def]
  | a :: c :: tl₁, b :: tl₂, _, _, hlink => by
    have ih := pathEdges_append_tail_aux (c :: tl₁) (b :: tl₂) (List.cons_ne_nil _ _)
      (List.cons_ne_nil _ _) (by simpa using hlink)
    simpa [pathEdges_def] using ih

private lemma pathCanceled_append_tail_aux {d s N : ℕ} :
    ∀ (ω₁ ω₂ : List (BoxSite d s N)), ω₁ ≠ [] → ω₂ ≠ [] →
      ω₁.getLast? = ω₂.head? →
      pathCanceled (ω₁ ++ ω₂.tail) = pathCanceled ω₁ ∪ pathCanceled ω₂
  | [], _, h1, _, _ => (h1 rfl).elim
  | _, [], _, h2, _ => (h2 rfl).elim
  | [a], b :: tl, _, _, hlink => by
    simp only [List.getLast?_singleton, List.head?_cons, Option.some.injEq] at hlink
    subst hlink; simp [pathCanceled_def]
  | a :: c :: tl₁, b :: tl₂, _, _, hlink => by
    have ih := pathCanceled_append_tail_aux (c :: tl₁) (b :: tl₂) (List.cons_ne_nil _ _)
      (List.cons_ne_nil _ _) (by simpa using hlink)
    simpa [pathCanceled_def, Finset.union_assoc] using congrArg (canceledBy a c ∪ ·) ih

private lemma disjoint_pathEdges_toList {d s N : ℕ} :
    ∀ {n : ℕ} {C : Finset (Sym2 (BoxSite d s N))} {x : BoxSite d s N}
      (dp : DecompPath d s N n C x), Disjoint C (pathEdges dp.toList).toFinset
  | 0, C, x, DecompPath.zero _ ω₁ hω₁ => by
    rw [Finset.disjoint_left]
    intro b hbC hbp
    obtain ⟨i, hi, rfl⟩ := (mem_pathEdges_iff ω₁ b).mp (List.mem_toFinset.mp hbp)
    obtain ⟨e, heS, heeq⟩ := mem_edgePairSet.mp (hω₁.2.2.2 i hi).1
    exact (Finset.mem_sdiff.mp heS).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ e, heeq ▸ hbC⟩)
  | _ + 1, C, x, DecompPath.succ u₁ ω₁ hω₁ dir ht₁ hs₁ rest => by
    simp only [DecompPath.toList]
    let z₁ := sliceSite d (sliceCoord x) u₁
    let x' := sliceSite d ⟨x.val.2 + verticalStepVec dir, ht₁⟩ u₁
    have hω₁_ne : ω₁ ≠ [] := by
      intro hnil; have hh := hω₁.1; simp [hnil] at hh
    have hrest_ne : rest.toList ≠ [] := decompPath_toList_ne_nil rest
    have hlink1 : ω₁.getLast? = ([z₁, x'] : List (BoxSite d s N)).head? := hω₁.2.1
    have hlink12 : (ω₁ ++ ([z₁, x'] : List (BoxSite d s N)).tail).getLast? =
        rest.toList.head? := by
      have heq : ω₁ ++ ([z₁, x'] : List (BoxSite d s N)).tail = ω₁ ++ [x'] := rfl
      rw [heq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x' [])]
      simpa using (decompPath_toList_head? rest).symm
    have hcat : ω₁ ++ rest.toList = (ω₁ ++ ([z₁, x'] : List (BoxSite d s N)).tail) ++
        rest.toList.tail := by
      cases hrt : rest.toList with
      | nil => exact (hrest_ne hrt).elim
      | cons a tl =>
        have hh := decompPath_toList_head? rest
        rw [hrt, List.head?_cons, Option.some.injEq] at hh
        subst hh; simp [x']
    have hpe : pathEdges (ω₁ ++ rest.toList) =
        pathEdges ω₁ ++ pathEdges [z₁, x'] ++ pathEdges rest.toList := by
      rw [hcat, pathEdges_append_tail_aux _ _
        (List.append_ne_nil_of_left_ne_nil hω₁_ne _) hrest_ne hlink12,
        pathEdges_append_tail_aux ω₁ [z₁, x'] hω₁_ne (List.cons_ne_nil _ _) hlink1]
    rw [hpe, List.toFinset_append, List.toFinset_append, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Finset.disjoint_left]
      intro b hbC hbp
      obtain ⟨i, hi, rfl⟩ := (mem_pathEdges_iff ω₁ b).mp (List.mem_toFinset.mp hbp)
      obtain ⟨e, heS, heeq⟩ := mem_edgePairSet.mp (hω₁.2.2.2 i hi).1
      exact (Finset.mem_sdiff.mp heS).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ e, heeq ▸ hbC⟩)
    · rw [Finset.disjoint_left]
      intro b hbC hbp
      have hbeq : b = s(z₁, x') := by simpa [pathEdges_def] using hbp
      exact hs₁ (hbeq ▸ hbC)
    · exact Finset.disjoint_of_subset_left
        (Finset.subset_union_left.trans Finset.subset_union_left)
        (disjoint_pathEdges_toList rest)

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hsinh : 0 ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    have := Real.exp_le_exp.mpr (show -x ≤ x by linarith)
    linarith
  exact div_nonneg hsinh (Real.cosh_pos x).le

/-- **Factorized backbone weight bound**:
$$\rho_{E_N}(\omega) \le (\tanh J_s)^n \prod_{k=1}^{n+1}
  \rho_{E_N^{t_{k-1}} \setminus F_k^*}(\omega_k).$$ -/
theorem backboneWeight_le_decompWeight {d s N : ℕ} {J_d J_s : ℝ} (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s) :
    ∀ {n : ℕ} {C : Finset (Sym2 (BoxSite d s N))} {x : BoxSite d s N}
      (dp : DecompPath d s N n C x),
      backboneWeight (Finset.univ \ canceledPairEdges C) J_d J_s dp.toList ≤
        dp.decompWeight J_d J_s
  | 0, C, x, DecompPath.zero u₁ ω₁ hω₁ => by
    dsimp only [DecompPath.toList, DecompPath.decompWeight]
    have hsub : sliceEdges d s N (sliceCoord x) \ canceledPairEdges C ⊆
        Finset.univ \ canceledPairEdges C :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
    rw [← backboneWeight_slice_eq_zero_Js Finset.sdiff_subset J_d J_s ω₁]
    exact backboneWeight_le_of_subset hsub hJd hJs
      (usedEdges_eq_of_subset hsub (mem_consistentPaths.mpr hω₁))
  | _ + 1, C, x, DecompPath.succ u₁ ω₁ hω₁ dir ht₁ hs₁ rest => by
    simp only [DecompPath.toList, DecompPath.decompWeight]
    let z₁ := sliceSite d (sliceCoord x) u₁
    let x' := sliceSite d ⟨x.val.2 + verticalStepVec dir, ht₁⟩ u₁
    let U₀ := Finset.univ \ canceledPairEdges C
    have hω₁_ne : ω₁ ≠ [] := by
      intro hnil; have hh := hω₁.1; simp [hnil] at hh
    have hrest_ne : rest.toList ≠ [] := decompPath_toList_ne_nil rest
    have hstep_ne : ([z₁, x'] : List (BoxSite d s N)) ≠ [] := List.cons_ne_nil _ _
    have hlink1 : ω₁.getLast? = ([z₁, x'] : List (BoxSite d s N)).head? := hω₁.2.1
    have hlink12 : (ω₁ ++ ([z₁, x'] : List (BoxSite d s N)).tail).getLast? =
        rest.toList.head? := by
      have heq : ω₁ ++ ([z₁, x'] : List (BoxSite d s N)).tail = ω₁ ++ [x'] := rfl
      rw [heq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x' [])]
      simpa using (decompPath_toList_head? rest).symm
    have hcat : ω₁ ++ rest.toList = (ω₁ ++ ([z₁, x'] : List (BoxSite d s N)).tail) ++
        rest.toList.tail := by
      cases hrt : rest.toList with
      | nil => exact (hrest_ne hrt).elim
      | cons a tl =>
        have hh := decompPath_toList_head? rest
        rw [hrt, List.head?_cons, Option.some.injEq] at hh
        subst hh; simp [x']
    have hdisj1 : Disjoint (pathCanceled ω₁)
        (pathEdges ([z₁, x'] : List (BoxSite d s N))).toFinset := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      have hbeq : b = s(z₁, x') := by simpa [pathEdges_def] using hb2
      subst hbeq
      obtain ⟨i, hi, hbi⟩ := (mem_pathCanceled_iff ω₁ _).mp hb1
      obtain ⟨w, hw_eq, _⟩ := mem_canceledBy.mp hbi
      have hx'_vert : x'.val.2 = (sliceCoord x).1 := by
        rcases Sym2.eq_iff.mp hw_eq with ⟨hz1_eq, _⟩ | ⟨_, hxi⟩
        · exact (hω₁.2.2.1 i hi hz1_eq.symm).elim
        · rw [hxi]
          exact sliceCoord_eq_of_isConsistentPath_slice hω₁ rfl (ω₁[i])
            (List.getElem_mem _)
      simp only [x', sliceSite_val, sliceCoord] at hx'_vert
      have h0 : verticalStepVec dir = 0 := by
        ext j; have hj := congrFun hx'_vert j; simp only [Pi.add_apply] at hj
        change verticalStepVec dir j = 0; omega
      exact verticalStepVec_ne_zero dir h0
    have hdisj2 : Disjoint (pathCanceled (ω₁ ++ ([z₁, x'] : List (BoxSite d s N)).tail))
        (pathEdges rest.toList).toFinset := by
      rw [pathCanceled_append_tail_aux ω₁ [z₁, x'] hω₁_ne hstep_ne hlink1]
      have hpc_step : pathCanceled [z₁, x'] = canceledBy z₁ x' := by
        simp [pathCanceled_def]
      rw [hpc_step]
      have hsubC : pathCanceled ω₁ ∪ canceledBy z₁ x' ⊆
          C ∪ pathCanceled ω₁ ∪ canceledBy z₁ x' :=
        Finset.union_subset
          (Finset.subset_union_right.trans Finset.subset_union_left)
          Finset.subset_union_right
      exact Finset.disjoint_of_subset_left hsubC (disjoint_pathEdges_toList rest)
    have hU1 : U₀ \ canceledEdges U₀ ω₁ =
        Finset.univ \ canceledPairEdges (C ∪ pathCanceled ω₁) := by
      ext e
      simp only [U₀, Finset.mem_sdiff, Finset.mem_univ, true_and, canceledPairEdges_def,
        canceledEdges_def, Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ fun hc ↦ hc.elim h1 fun hpc ↦ h2 ⟨h1, hpc⟩,
        fun h ↦ ⟨fun hc ↦ h (Or.inl hc), fun ⟨_, hpc⟩ ↦ h (Or.inr hpc)⟩⟩
    have hU2 : (U₀ \ canceledEdges U₀ ω₁) \
        canceledEdges (U₀ \ canceledEdges U₀ ω₁) [z₁, x'] =
        Finset.univ \ canceledPairEdges (C ∪ pathCanceled ω₁ ∪ canceledBy z₁ x') := by
      rw [hU1]; ext e
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, canceledPairEdges_def,
        canceledEdges_def, pathCanceled_def, List.tail_cons, List.zipWith_cons_cons,
        List.zipWith_nil_right, List.foldr_cons, List.foldr_nil, Finset.union_empty,
        Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ fun hc ↦ hc.elim h1 fun hcb ↦ h2 ⟨h1, hcb⟩,
        fun h ↦ ⟨fun hc ↦ h (Or.inl hc), fun ⟨_, hcb⟩ ↦ h (Or.inr hcb)⟩⟩
    have hU12 : U₀ \ canceledEdges U₀ (ω₁ ++ ([z₁, x'] : List (BoxSite d s N)).tail) =
        Finset.univ \ canceledPairEdges (C ∪ pathCanceled ω₁ ∪ canceledBy z₁ x') := by
      have hpc := pathCanceled_append_tail_aux ω₁ [z₁, x'] hω₁_ne hstep_ne hlink1
      have hpc_step : pathCanceled [z₁, x'] = canceledBy z₁ x' := by simp [pathCanceled_def]
      rw [hpc_step] at hpc
      ext e
      simp only [U₀, Finset.mem_sdiff, Finset.mem_univ, true_and, canceledPairEdges_def,
        canceledEdges_def, hpc, Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ fun hc ↦ hc.elim
          (fun hc' ↦ hc'.elim h1 fun hpc' ↦ h2 ⟨h1, Or.inl hpc'⟩)
          (fun hcb ↦ h2 ⟨h1, Or.inr hcb⟩),
        fun h ↦ ⟨fun hc ↦ h (Or.inl (Or.inl hc)),
          fun ⟨_, h2⟩ ↦ h2.elim (fun hpc' ↦ h (Or.inl (Or.inr hpc')))
            (fun hcb ↦ h (Or.inr hcb))⟩⟩
    rw [hcat, backboneWeight_append U₀ hJd hJs
        (List.append_ne_nil_of_left_ne_nil hω₁_ne _) hrest_ne hlink12 hdisj2,
      backboneWeight_append U₀ hJd hJs hω₁_ne hstep_ne hlink1 hdisj1,
      hU12]
    have hb1 : backboneWeight U₀ J_d J_s ω₁ ≤
        backboneWeight (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) J_d 0 ω₁ := by
      have hsub : sliceEdges d s N (sliceCoord x) \ canceledPairEdges C ⊆ U₀ :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
      rw [← backboneWeight_slice_eq_zero_Js Finset.sdiff_subset J_d J_s ω₁]
      exact backboneWeight_le_of_subset hsub hJd hJs
        (usedEdges_eq_of_subset hsub (mem_consistentPaths.mpr hω₁))
    have hadj_s1 : anisoAdj z₁.val x'.val := by
      rw [anisoAdj_iff]
      right
      refine ⟨rfl, ?_⟩
      simp only [z₁, x', sliceSite_val, sliceCoord, intL1Dist_def]
      have hsub_eq : x.val.2 - (x.val.2 + verticalStepVec dir) = -verticalStepVec dir := by
        ext j; simp
      rw [hsub_eq, intL1Norm_neg, intL1Norm_verticalStepVec]
    let e_s1 : Edge d s N := mkEdge hadj_s1
    have he_s1_mem : e_s1 ∈ U₀ \ canceledEdges U₀ ω₁ := by
      rw [hU1, Finset.mem_sdiff]
      refine ⟨Finset.mem_univ e_s1, ?_⟩
      simp only [canceledPairEdges_def, Finset.mem_filter, Finset.mem_univ, true_and, e_s1,
        edgeEnds_mkEdge, Finset.mem_union]
      rintro (hc | hpc)
      · exact hs₁ hc
      · exact Finset.disjoint_left.mp hdisj1 hpc (by simp [pathEdges_def])
    have hb2 : backboneWeight (U₀ \ canceledEdges U₀ ω₁) J_d J_s [z₁, x'] ≤ Real.tanh J_s := by
      have hle := backboneWeight_le_prod_tanh (U₀ \ canceledEdges U₀ ω₁) hJd hJs [z₁, x']
      have hused : usedEdges (U₀ \ canceledEdges U₀ ω₁) [z₁, x'] = {e_s1} := by
        ext e
        simp only [usedEdges_def, Finset.mem_filter, Finset.mem_singleton, pathEdges_def,
          List.tail_cons, List.zipWith_cons_cons, List.zipWith_nil_right, List.mem_singleton]
        refine ⟨fun ⟨_, heq⟩ ↦ edgeEnds_injective heq, fun heq ↦ heq ▸ ⟨he_s1_mem, rfl⟩⟩
      rw [hused, Finset.prod_singleton,
        anisoCoupling_of_isVertical J_d J_s ((isVertical_mkEdge hadj_s1).mpr rfl)] at hle
      exact hle
    have hb3 : backboneWeight (Finset.univ \ canceledPairEdges
        (C ∪ pathCanceled ω₁ ∪ canceledBy z₁ x')) J_d J_s rest.toList ≤
        rest.decompWeight J_d J_s :=
      backboneWeight_le_decompWeight hJd hJs rest
    have hnn1 : 0 ≤ backboneWeight U₀ J_d J_s ω₁ := backboneWeight_nonneg U₀ hJd hJs ω₁
    have hnn2 : 0 ≤ backboneWeight (U₀ \ canceledEdges U₀ ω₁) J_d J_s [z₁, x'] :=
      backboneWeight_nonneg _ hJd hJs _
    have hnn3 : 0 ≤ backboneWeight (Finset.univ \ canceledPairEdges
        (C ∪ pathCanceled ω₁ ∪ canceledBy z₁ x')) J_d J_s rest.toList :=
      backboneWeight_nonneg _ hJd hJs _
    have htanh_nn : 0 ≤ Real.tanh J_s := tanh_nonneg_of_nonneg hJs
    calc backboneWeight U₀ J_d J_s ω₁ *
            backboneWeight (U₀ \ canceledEdges U₀ ω₁) J_d J_s [z₁, x'] *
            backboneWeight (Finset.univ \ canceledPairEdges
              (C ∪ pathCanceled ω₁ ∪ canceledBy z₁ x')) J_d J_s rest.toList
        ≤ backboneWeight (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) J_d 0 ω₁ *
            Real.tanh J_s * rest.decompWeight J_d J_s := by
          exact mul_le_mul (mul_le_mul hb1 hb2 hnn2 (hnn1.trans hb1)) hb3 hnn3
            (mul_nonneg (hnn1.trans hb1) htanh_nn)

private lemma sum_slice_planar_le {d s N : ℕ} {J_d : ℝ} (hJd : 0 ≤ J_d)
    (C : Finset (Sym2 (BoxSite d s N))) (x : BoxSite d s N) :
    (∑ u₁ : intLInfBall (0 : Fin d → ℤ) N,
      ∑ ω₁ ∈ consistentPaths (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C)
        x (sliceSite d (sliceCoord x) u₁),
        backboneWeight (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) J_d 0 ω₁) ≤
    sliceFiniteSusceptibility d s N ⟨0, self_mem_intLInfBall 0 N⟩ J_d := by
  let t₀ := sliceCoord x
  have hterm : ∀ u₁ : intLInfBall (0 : Fin d → ℤ) N,
      (∑ ω₁ ∈ consistentPaths (sliceEdges d s N t₀ \ canceledPairEdges C)
          x (sliceSite d t₀ u₁),
        backboneWeight (sliceEdges d s N t₀ \ canceledPairEdges C) J_d 0 ω₁) ≤
      sliceTwoPointCorr t₀ J_d x (sliceSite d t₀ u₁) := fun u₁ ↦ by
    rw [← subTwoPointCorr_eq_sum_backboneWeight _ hJd le_rfl, sliceTwoPointCorr_def]
    exact subTwoPointCorr_mono Finset.sdiff_subset hJd le_rfl _ _
  have hsum_eq : (∑ u₁ : intLInfBall (0 : Fin d → ℤ) N,
        sliceTwoPointCorr t₀ J_d x (sliceSite d t₀ u₁)) =
      ∑ y ∈ sliceVertices d s N t₀, sliceTwoPointCorr t₀ J_d x y := by
    refine Finset.sum_bij (fun u₁ _ ↦ sliceSite d t₀ u₁)
      (fun u₁ _ ↦ sliceSite_mem_sliceVertices d t₀ u₁)
      (fun a _ b _ hab ↦ Subtype.ext (congrArg (fun z : BoxSite d s N ↦ z.val.1) hab))
      (fun y hy ↦ ⟨⟨y.val.1, (mem_box.mp y.mem).1⟩, Finset.mem_univ _,
        BoxSite.ext (Prod.ext rfl (mem_sliceVertices.mp hy).symm)⟩)
      (fun _ _ ↦ rfl)
  have hx_mem : x ∈ sliceVertices d s N t₀ := mem_sliceVertices.mpr rfl
  calc (∑ u₁ : intLInfBall (0 : Fin d → ℤ) N,
          ∑ ω₁ ∈ consistentPaths (sliceEdges d s N t₀ \ canceledPairEdges C)
            x (sliceSite d t₀ u₁),
            backboneWeight (sliceEdges d s N t₀ \ canceledPairEdges C) J_d 0 ω₁)
      ≤ ∑ u₁ : intLInfBall (0 : Fin d → ℤ) N,
          sliceTwoPointCorr t₀ J_d x (sliceSite d t₀ u₁) :=
        Finset.sum_le_sum fun u₁ _ ↦ hterm u₁
    _ = ∑ y ∈ sliceVertices d s N t₀, sliceTwoPointCorr t₀ J_d x y := hsum_eq
    _ ≤ sliceFiniteSusceptibility d s N t₀ J_d :=
        Finset.le_sup' (f := fun z ↦ ∑ y ∈ sliceVertices d s N t₀, sliceTwoPointCorr t₀ J_d z y)
          hx_mem
    _ = sliceFiniteSusceptibility d s N ⟨0, self_mem_intLInfBall 0 N⟩ J_d :=
        sliceFiniteSusceptibility_eq_zero d s N t₀ J_d

private lemma sum_stepChoice_eq {d s N : ℕ} {J_d J_s : ℝ}
    (C : Finset (Sym2 (BoxSite d s N))) (x : BoxSite d s N) (c : ℝ) :
    (∑ sc : StepChoice d s N C x,
      backboneWeight (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) J_d 0 sc.ω₁.1 *
        (Real.tanh J_s * c)) =
      ∑ u₁ : intLInfBall (0 : Fin d → ℤ) N,
        (∑ ω₁ ∈ consistentPaths (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C)
          x (sliceSite d (sliceCoord x) u₁),
          backboneWeight (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) J_d 0 ω₁) *
        (∑ _p : { dir : VerticalDir s //
            ∃ ht₁ : x.val.2 + verticalStepVec dir ∈ intLInfBall (0 : Fin s → ℤ) N,
              s(sliceSite d (sliceCoord x) u₁,
                sliceSite d ⟨x.val.2 + verticalStepVec dir, ht₁⟩ u₁) ∉ C },
          Real.tanh J_s * c) := by
  have h1 : ∀ u₁ : intLInfBall (0 : Fin d → ℤ) N,
      (∑ ω₁ : {ω₁ : List (BoxSite d s N) //
          IsConsistentPath (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C)
            x (sliceSite d (sliceCoord x) u₁) ω₁},
        backboneWeight (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) J_d 0 ω₁.1) =
      ∑ ω₁ ∈ consistentPaths (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C)
        x (sliceSite d (sliceCoord x) u₁),
        backboneWeight (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) J_d 0 ω₁ := by
    intro u₁
    let eqvω : {ω₁ : List (BoxSite d s N) //
          IsConsistentPath (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C)
            x (sliceSite d (sliceCoord x) u₁) ω₁} ≃
        {ω₁ : List (BoxSite d s N) //
          ω₁ ∈ consistentPaths (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C)
            x (sliceSite d (sliceCoord x) u₁)} :=
      ⟨fun ⟨ω₁, h⟩ ↦ ⟨ω₁, mem_consistentPaths.mpr h⟩,
       fun ⟨ω₁, h⟩ ↦ ⟨ω₁, mem_consistentPaths.mp h⟩,
       fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [← Finset.sum_coe_sort (consistentPaths
      (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) x (sliceSite d (sliceCoord x) u₁)),
      ← eqvω.sum_comp]
    rfl
  rw [← (stepChoiceEquiv d s N C x).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
  rw [Fintype.sum_sigma]
  dsimp only [stepChoiceEquiv, Equiv.coe_fn_mk]
  rw [← h1 u₁, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
  exact (Finset.mul_sum _ _ _).symm

private lemma sum_stepChoice_bound {d s N : ℕ} {J_d J_s : ℝ} (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s)
    (C : Finset (Sym2 (BoxSite d s N))) (x : BoxSite d s N) (c : ℝ) (hc : 0 ≤ c) :
    (∑ sc : StepChoice d s N C x,
      backboneWeight (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) J_d 0 sc.ω₁.1 *
        (Real.tanh J_s * c)) ≤
      (2 * (s : ℝ) * Real.tanh J_s) *
        (sliceFiniteSusceptibility d s N ⟨0, self_mem_intLInfBall 0 N⟩ J_d * c) := by
  let χ₀ := sliceFiniteSusceptibility d s N ⟨0, self_mem_intLInfBall 0 N⟩ J_d
  have hdir_le : ∀ u₁ : intLInfBall (0 : Fin d → ℤ) N,
      (∑ _p : { dir : VerticalDir s //
          ∃ ht₁ : x.val.2 + verticalStepVec dir ∈ intLInfBall (0 : Fin s → ℤ) N,
            s(sliceSite d (sliceCoord x) u₁,
              sliceSite d ⟨x.val.2 + verticalStepVec dir, ht₁⟩ u₁) ∉ C },
        Real.tanh J_s * c) ≤
      2 * (s : ℝ) * Real.tanh J_s * c := by
    intro u₁
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (Finset.univ : Finset { dir : VerticalDir s //
        ∃ ht₁ : x.val.2 + verticalStepVec dir ∈ intLInfBall (0 : Fin s → ℤ) N,
          s(sliceSite d (sliceCoord x) u₁,
            sliceSite d ⟨x.val.2 + verticalStepVec dir, ht₁⟩ u₁) ∉ C }).card ≤ 2 * s := by
      rw [Finset.card_univ]
      exact (Fintype.card_subtype_le _).trans (card_verticalDir s).le
    have hcast : ((Finset.univ : Finset { dir : VerticalDir s //
        ∃ ht₁ : x.val.2 + verticalStepVec dir ∈ intLInfBall (0 : Fin s → ℤ) N,
          s(sliceSite d (sliceCoord x) u₁,
            sliceSite d ⟨x.val.2 + verticalStepVec dir, ht₁⟩ u₁) ∉ C }).card : ℝ) ≤
        (2 : ℝ) * (s : ℝ) := by exact_mod_cast hcard_le
    calc ((Finset.univ : Finset _).card : ℝ) * (Real.tanh J_s * c)
        ≤ ((2 : ℝ) * (s : ℝ)) * (Real.tanh J_s * c) :=
          mul_le_mul_of_nonneg_right hcast (mul_nonneg (tanh_nonneg_of_nonneg hJs) hc)
      _ = 2 * (s : ℝ) * Real.tanh J_s * c := by ring
  have hfactor_nn : 0 ≤ 2 * (s : ℝ) * Real.tanh J_s * c :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg s))
      (tanh_nonneg_of_nonneg hJs)) hc
  calc (∑ sc : StepChoice d s N C x,
          backboneWeight (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) J_d 0 sc.ω₁.1 *
            (Real.tanh J_s * c))
      = ∑ u₁ : intLInfBall (0 : Fin d → ℤ) N,
          (∑ ω₁ ∈ consistentPaths (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C)
            x (sliceSite d (sliceCoord x) u₁),
            backboneWeight (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) J_d 0 ω₁) *
          (∑ _p : { dir : VerticalDir s //
              ∃ ht₁ : x.val.2 + verticalStepVec dir ∈ intLInfBall (0 : Fin s → ℤ) N,
                s(sliceSite d (sliceCoord x) u₁,
                  sliceSite d ⟨x.val.2 + verticalStepVec dir, ht₁⟩ u₁) ∉ C },
            Real.tanh J_s * c) := sum_stepChoice_eq C x c
    _ ≤ ∑ u₁ : intLInfBall (0 : Fin d → ℤ) N,
          (∑ ω₁ ∈ consistentPaths (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C)
            x (sliceSite d (sliceCoord x) u₁),
            backboneWeight (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) J_d 0 ω₁) *
          (2 * (s : ℝ) * Real.tanh J_s * c) := by
        refine Finset.sum_le_sum fun u₁ _ ↦ mul_le_mul_of_nonneg_left (hdir_le u₁) ?_
        exact Finset.sum_nonneg fun ω₁ _ ↦ backboneWeight_nonneg _ hJd le_rfl _
    _ = (∑ u₁ : intLInfBall (0 : Fin d → ℤ) N,
          ∑ ω₁ ∈ consistentPaths (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C)
            x (sliceSite d (sliceCoord x) u₁),
            backboneWeight (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) J_d 0 ω₁) *
        (2 * (s : ℝ) * Real.tanh J_s * c) := (Finset.sum_mul _ _ _).symm
    _ ≤ χ₀ * (2 * (s : ℝ) * Real.tanh J_s * c) :=
        mul_le_mul_of_nonneg_right (sum_slice_planar_le hJd C x) hfactor_nn
    _ = (2 * (s : ℝ) * Real.tanh J_s) * (χ₀ * c) := by ring

/-- Inductive bound on the sum of factorized path weights with $n$ vertical jumps:
$$\sum_{\mathrm{dp} \in \mathrm{DecompPath}_n} \mathrm{decompWeight}(\mathrm{dp}) \le
  (2s \tanh J_s)^n (\chi_{\Lambda_N^0}(J_d))^{n+1}.$$ -/
theorem sum_decompWeight_le {d s N : ℕ} {J_d J_s : ℝ} (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s) :
    ∀ (n : ℕ) (C : Finset (Sym2 (BoxSite d s N))) (x : BoxSite d s N),
      (∑ dp : DecompPath d s N n C x, dp.decompWeight J_d J_s) ≤
        (2 * (s : ℝ) * Real.tanh J_s) ^ n *
          (sliceFiniteSusceptibility d s N ⟨0, self_mem_intLInfBall 0 N⟩ J_d) ^ (n + 1)
  | 0, C, x => by
    have hrew : (∑ dp : DecompPath d s N 0 C x, dp.decompWeight J_d J_s) =
        ∑ u₁ : intLInfBall (0 : Fin d → ℤ) N,
          ∑ ω₁ ∈ consistentPaths (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C)
            x (sliceSite d (sliceCoord x) u₁),
            backboneWeight (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) J_d 0 ω₁ := by
      rw [← (decompPathZeroEquiv d s N C x).sum_comp, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      let eqvω : {ω₁ : List (BoxSite d s N) //
            IsConsistentPath (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C)
              x (sliceSite d (sliceCoord x) u₁) ω₁} ≃
          {ω₁ : List (BoxSite d s N) //
            ω₁ ∈ consistentPaths (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C)
              x (sliceSite d (sliceCoord x) u₁)} :=
        ⟨fun ⟨ω₁, h⟩ ↦ ⟨ω₁, mem_consistentPaths.mpr h⟩,
         fun ⟨ω₁, h⟩ ↦ ⟨ω₁, mem_consistentPaths.mp h⟩,
         fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      rw [← Finset.sum_coe_sort (consistentPaths
        (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) x (sliceSite d (sliceCoord x) u₁)),
        ← eqvω.sum_comp]
      rfl
    rw [hrew, pow_zero, one_mul, pow_one]
    exact sum_slice_planar_le hJd C x
  | n + 1, C, x => by
    let χ₀ := sliceFiniteSusceptibility d s N ⟨0, self_mem_intLInfBall 0 N⟩ J_d
    have hχ₀_nn : 0 ≤ χ₀ := (one_le_sliceFiniteSusceptibility d s N _ hJd).trans' zero_le_one
    have htanh_nn : 0 ≤ Real.tanh J_s := tanh_nonneg_of_nonneg hJs
    let c := (2 * (s : ℝ) * Real.tanh J_s) ^ n * χ₀ ^ (n + 1)
    have hc_nn : 0 ≤ c := by positivity
    rw [← (decompPathSuccEquiv d s N n C x).sum_comp, Fintype.sum_sigma]
    have hsc_le : ∀ sc : StepChoice d s N C x,
        (∑ rest : DecompPath d s N n
            (C ∪ pathCanceled sc.ω₁.1 ∪
              canceledBy (sliceSite d (sliceCoord x) sc.u₁)
                (sliceSite d ⟨x.val.2 + verticalStepVec sc.dir, sc.ht₁⟩ sc.u₁))
            (sliceSite d ⟨x.val.2 + verticalStepVec sc.dir, sc.ht₁⟩ sc.u₁),
          (decompPathSuccEquiv d s N n C x ⟨sc, rest⟩).decompWeight J_d J_s) ≤
        backboneWeight (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) J_d 0 sc.ω₁.1 *
          (Real.tanh J_s * c) := fun sc ↦ by
      simp only [decompPathSuccEquiv, Equiv.coe_fn_mk, DecompPath.decompWeight, mul_assoc,
        ← Finset.mul_sum]
      have hbw_nn : 0 ≤ backboneWeight
          (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) J_d 0 sc.ω₁.1 :=
        backboneWeight_nonneg _ hJd le_rfl _
      have hih := sum_decompWeight_le (d := d) (s := s) (N := N) hJd hJs n
        (C ∪ pathCanceled sc.ω₁.1 ∪
          canceledBy (sliceSite d (sliceCoord x) sc.u₁)
            (sliceSite d ⟨x.val.2 + verticalStepVec sc.dir, sc.ht₁⟩ sc.u₁))
        (sliceSite d ⟨x.val.2 + verticalStepVec sc.dir, sc.ht₁⟩ sc.u₁)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hih htanh_nn) hbw_nn
    calc (∑ sc : StepChoice d s N C x,
            ∑ rest : DecompPath d s N n _ _,
              (decompPathSuccEquiv d s N n C x ⟨sc, rest⟩).decompWeight J_d J_s)
        ≤ ∑ sc : StepChoice d s N C x,
            backboneWeight (sliceEdges d s N (sliceCoord x) \ canceledPairEdges C) J_d 0 sc.ω₁.1 *
              (Real.tanh J_s * c) :=
          Finset.sum_le_sum fun sc _ ↦ hsc_le sc
      _ ≤ (2 * (s : ℝ) * Real.tanh J_s) * (χ₀ * c) :=
          sum_stepChoice_bound hJd hJs C x c hc_nn
      _ = (2 * (s : ℝ) * Real.tanh J_s) ^ (n + 1) * χ₀ ^ (n + 1 + 1) := by
          dsimp only [c]
          rw [pow_succ' (2 * (s : ℝ) * Real.tanh J_s) n, pow_succ' χ₀ (n + 1)]
          ring

end PathDecompositionTheorems

end Papers.arxiv_2404_07079

end

public section

namespace Papers.arxiv_2404_07079

open Combinatorics.Grid Finset ProbabilityTheory SimpleGraph

section FiniteSusceptibilityBound

private noncomputable instance instNonemptySigmaDecomp (d s N : ℕ) (x : BoxSite d s N) :
    Nonempty (Σ n : ℕ, DecompPath d s N n ∅ x) := by
  obtain ⟨n, dp, _⟩ := exists_decompPath_aux 1 ∅ x x [x] rfl (isConsistentPath_singleton _ x)
  exact ⟨⟨n, dp⟩⟩

private noncomputable def chooseDecompPath {d s N : ℕ} (x : BoxSite d s N)
    (p : Σ _ : BoxSite d s N, List (BoxSite d s N)) :
    Σ n : ℕ, DecompPath d s N n ∅ x :=
  Classical.epsilon fun q : Σ n : ℕ, DecompPath d s N n ∅ x ↦ q.2.toList = p.2

private lemma chooseDecompPath_toList {d s N : ℕ} (x : BoxSite d s N)
    {p : Σ _ : BoxSite d s N, List (BoxSite d s N)}
    (hp : p.2 ∈ consistentPaths Finset.univ x p.1) :
    (chooseDecompPath x p).2.toList = p.2 := by
  have hex : ∃ q : Σ n : ℕ, DecompPath d s N n ∅ x, q.2.toList = p.2 := by
    obtain ⟨n, dp, hdp⟩ := exists_decompPath_aux p.2.length ∅ x p.1 p.2 rfl
      (by simpa [mem_consistentPaths] using hp)
    exact ⟨⟨n, dp⟩, hdp⟩
  rw [chooseDecompPath]
  exact Classical.epsilon_spec hex

private lemma chooseDecompPath_fst_lt {d s N : ℕ} (x : BoxSite d s N)
    {p : Σ _ : BoxSite d s N, List (BoxSite d s N)}
    (hp : p.2 ∈ consistentPaths Finset.univ x p.1) :
    (chooseDecompPath x p).1 < Fintype.card (Edge d s N) + 1 := by
  have hge := decompPath_toList_length_ge (chooseDecompPath x p).2
  rw [chooseDecompPath_toList x hp] at hge
  have hlen := length_le_of_isConsistentPath (mem_consistentPaths.mp hp)
  rw [Finset.card_univ] at hlen
  omega

private lemma sum_twoPointCorr_le_sum_decomp {d s N : ℕ} {J_d J_s : ℝ}
    (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s) (x : BoxSite d s N) :
    (∑ y : BoxSite d s N, twoPointCorr J_d J_s x y) ≤
      ∑ n ∈ Finset.range (Fintype.card (Edge d s N) + 1),
        ∑ dp : DecompPath d s N n ∅ x, dp.decompWeight J_d J_s := by
  classical
  set S := (Finset.univ : Finset (BoxSite d s N)).sigma (fun y ↦ consistentPaths Finset.univ x y)
  have hterm : ∀ y : BoxSite d s N, twoPointCorr J_d J_s x y =
      ∑ ω ∈ consistentPaths Finset.univ x y, backboneWeight Finset.univ J_d J_s ω := fun y ↦ by
    rw [twoPointCorr_def, subTwoPointCorr_eq_sum_backboneWeight Finset.univ hJd hJs]
  have h1 : (∑ y : BoxSite d s N, twoPointCorr J_d J_s x y) =
      ∑ p ∈ S, backboneWeight Finset.univ J_d J_s p.2 := by
    simp_rw [hterm]
    rw [Finset.sum_sigma]
  have hfib : (∑ p ∈ S, backboneWeight Finset.univ J_d J_s p.2) =
      ∑ n ∈ Finset.range (Fintype.card (Edge d s N) + 1),
        ∑ p ∈ S with (chooseDecompPath x p).1 = n,
          backboneWeight Finset.univ J_d J_s p.2 := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun p hp ↦ ?_) _
    exact Finset.mem_range.mpr (chooseDecompPath_fst_lt x (Finset.mem_sigma.mp hp).2)
  have h3 : ∀ n ∈ Finset.range (Fintype.card (Edge d s N) + 1),
      (∑ p ∈ S with (chooseDecompPath x p).1 = n,
        backboneWeight Finset.univ J_d J_s p.2) ≤
      ∑ dp : DecompPath d s N n ∅ x, dp.decompWeight J_d J_s := by
    intro n _
    let toSig : DecompPath d s N n ∅ x → Σ _ : BoxSite d s N, List (BoxSite d s N) :=
      fun dp ↦ ⟨dp.toList.getLast (decompPath_toList_ne_nil dp), dp.toList⟩
    have hsub_img : S.filter (fun p ↦ (chooseDecompPath x p).1 = n) ⊆
        (Finset.univ : Finset (DecompPath d s N n ∅ x)).image toSig := by
      intro p hp
      obtain ⟨hpS, hpn⟩ := Finset.mem_filter.mp hp
      have hp' := (Finset.mem_sigma.mp hpS).2
      refine Finset.mem_image.mpr ⟨hpn ▸ (chooseDecompPath x p).2, Finset.mem_univ _, ?_⟩
      have hlist : (hpn ▸ (chooseDecompPath x p).2 : DecompPath d s N n ∅ x).toList = p.2 := by
        have htl := chooseDecompPath_toList x hp'
        generalize (chooseDecompPath x p) = q at hpn htl
        subst hpn
        exact htl
      have hne : p.2 ≠ [] := by rw [← hlist]; exact decompPath_toList_ne_nil _
      have hlast : p.2.getLast hne = p.1 := by
        have hl := (mem_consistentPaths.mp hp').2.1
        rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hl
        exact hl
      apply Sigma.ext
      · dsimp only [toSig]
        have h1 : (hpn ▸ (chooseDecompPath x p).2 : DecompPath d s N n ∅ x).toList.getLast
            (decompPath_toList_ne_nil _) = p.2.getLast hne := by
          congr 1
        exact h1.trans hlast
      · exact heq_of_eq hlist
    have hinj : Function.Injective toSig := by
      intro dp₁ dp₂ heq
      have hlist : dp₁.toList = dp₂.toList := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      exact eq_of_heq (decompPath_toList_inj_aux dp₁ dp₂ hlist).2
    calc (∑ p ∈ S with (chooseDecompPath x p).1 = n, backboneWeight Finset.univ J_d J_s p.2)
        ≤ ∑ p ∈ (Finset.univ : Finset (DecompPath d s N n ∅ x)).image toSig,
            backboneWeight Finset.univ J_d J_s p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img
            fun _ _ _ ↦ backboneWeight_nonneg _ hJd hJs _
      _ = ∑ dp : DecompPath d s N n ∅ x, backboneWeight Finset.univ J_d J_s dp.toList := by
          rw [Finset.sum_image (hinj.injOn)]
      _ ≤ ∑ dp : DecompPath d s N n ∅ x, dp.decompWeight J_d J_s :=
          Finset.sum_le_sum fun dp _ ↦ by
            have hle := backboneWeight_le_decompWeight hJd hJs dp
            rwa [canceledPairEdges_empty, Finset.sdiff_empty] at hle
  linarith [Finset.sum_le_sum h3]

/-- **Finite-volume anisotropic susceptibility upper bound**:
$$\chi_{\Lambda_N}(J_d, J_s) \le \sum_{n=0}^{|E_N|} (2s \tanh J_s)^n
  (\chi_{\Lambda_N^0}(J_d))^{n+1}.$$ -/
theorem finiteSusceptibility_le_sum (d s N : ℕ) {J_d J_s : ℝ} (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s) :
    finiteSusceptibility d s N J_d J_s ≤
      ∑ n ∈ Finset.range (Fintype.card (Edge d s N) + 1),
        (2 * (s : ℝ) * Real.tanh J_s) ^ n *
          (sliceFiniteSusceptibility d s N ⟨0, self_mem_intLInfBall 0 N⟩ J_d) ^ (n + 1) := by
  classical
  rw [finiteSusceptibility_def, Finset.sup'_le_iff]
  intro x _
  exact (sum_twoPointCorr_le_sum_decomp hJd hJs x).trans
    (Finset.sum_le_sum fun n _ ↦ sum_decompWeight_le hJd hJs n ∅ x)

end FiniteSusceptibilityBound

end Papers.arxiv_2404_07079

end
