module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Paszkiewicz, "The Convex Peano Curve
   Does Exist", arXiv:2407.03016, https://arxiv.org/abs/2407.03016v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03016.Offspring
public import Papers.arxiv_2407_03016.PacksAndStations

/-!
# Skeletons, Anti-Nets, Reflection Dualities, and Soul-Population Doubling

Coordinate skeletons, anti-nets, horizontal ordering relations, horizontal reflection dualities
between nets and anti-nets, intersection closure of $\varrho$-convex bodies with nonempty
interior, and the net/anti-net intersection-and-doubling construction of soul populations under
standard Lean axioms.

## Main declarations

* `IsSkeleton`, `IsSkeletonFor`, `SkelPrec`, `IsAntiNet`, `AntiSkelSucc`: coordinate skeletons
  $\mathcal{R}_n$ and $\mathcal{R}_n^t$, ordering $\boldsymbol{\chi} \prec_{i,j}^t \mathbf{s}$,
  anti-nets $\mathcal{A}_n^t$, and reverse ordering $\mathbf{s} \succ_{i,j}^t \boldsymbol{\chi}$.
* `isSkeletonFor_reflectX_iff`, `isAntiNet_reflectX_iff`, `antiSkelSucc_reflectX_iff`: horizontal
  reflection $I_x$ equivalences between nets and anti-nets.
* `inter_mem_rhoConvexFamily`, `exists_soulPopulation_of_net_antiNet_skeleton`: closure of
  $\mathcal{F}_{\beta'}$ under intersections with nonempty interior and construction of soul
  populations in $(\tau_{\beta'\gamma'})^{2n}$ from a net, anti-net, and skeleton.

## Source correspondence

* `IsSkeleton`, `IsSkeletonFor`, `SkelPrec`: `main.tex`
  lines 1287–1302 (`arXiv:2407.03016v1`).
* `IsAntiNet`, `AntiSkelSucc`, `isSkeletonFor_reflectX_iff`, `isAntiNet_reflectX_iff`,
  `antiSkelSucc_reflectX_iff`: `main.tex` lines 1350–1358 and
  1395–1402 (`arXiv:2407.03016v1`).
* `inter_mem_rhoConvexFamily`, `exists_soulPopulation_of_net_antiNet_skeleton`:
   (`main.tex` lines 1424–1512,
  `arXiv:2407.03016v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_03016

private theorem pair_empty_mem_soulFamilyRhoSigma {T : Set Plane} {β' γ' : ℝ} (hγ' : 0 ≤ γ')
    {u : Set Plane} (hu : u ∈ rhoConvexFamily T β') :
    (u, ∅) ∈ soulFamilyRhoSigma T β' γ' :=
  mem_soulFamilyRhoSigma_iff.mpr ⟨mem_soulFamilyRho_iff.mpr
    ⟨isSoul_iff.mpr ⟨Set.empty_subset _, (mem_rhoConvexFamily_iff.mp hu).1,
      by simpa using (mem_rhoConvexFamily_iff.mp hu).1⟩, hu, by simpa using hu⟩, by simpa using hγ'⟩

private theorem sdiff_pair_mem_soulFamilyRhoSigma {T : Set Plane} {β' γ' : ℝ} {a b : Set Plane}
    (ha : a ∈ rhoConvexFamily T β') (hc : a \ (a \ b) ∈ rhoConvexFamily T β')
    (hd : Metric.diam (a \ b) ≤ γ') : (a, a \ b) ∈ soulFamilyRhoSigma T β' γ' :=
  mem_soulFamilyRhoSigma_iff.mpr ⟨mem_soulFamilyRho_iff.mpr
    ⟨isSoul_iff.mpr ⟨Set.sdiff_subset, (mem_rhoConvexFamily_iff.mp ha).1,
      (mem_rhoConvexFamily_iff.mp hc).1⟩, ha, hc⟩, hd⟩

/-! ### 1. Skeletons, anti-nets, coordinate orderings, and horizontal reflection -/

/-- Skeleton $\boldsymbol{\chi} \in \mathcal{R}_n$: $n > 0$ and $0 \le \chi(l) - \chi(l - 1) \le
\gamma$ for all $1 \le l < n$. -/
def IsSkeleton (γ : ℝ) {n : ℕ} (χ : Fin n → ℝ) : Prop :=
  0 < n ∧ ∀ (l : Fin n) (hl : 0 < l.val),
    0 ≤ χ l - χ ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩ ∧
      χ l - χ ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩ ≤ γ

theorem isSkeleton_def (γ : ℝ) {n : ℕ} (χ : Fin n → ℝ) : IsSkeleton γ χ =
    (0 < n ∧ ∀ (l : Fin n) (hl : 0 < l.val),
      0 ≤ χ l - χ ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩ ∧
        χ l - χ ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩ ≤ γ) := by rfl
@[simp, grind =] theorem isSkeleton_iff {γ : ℝ} {n : ℕ} {χ : Fin n → ℝ} : IsSkeleton γ χ ↔
    0 < n ∧ ∀ (l : Fin n) (hl : 0 < l.val),
      0 ≤ χ l - χ ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩ ∧
        χ l - χ ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩ ≤ γ := by rfl
theorem IsSkeleton.pos {γ : ℝ} {n : ℕ} {χ : Fin n → ℝ} (h : IsSkeleton γ χ) : 0 < n := h.1

/-- Every skeleton $\boldsymbol{\chi} \in \mathcal{R}_n$ is monotone non-decreasing. -/
theorem IsSkeleton.monotone {γ : ℝ} {n : ℕ} {χ : Fin n → ℝ} (h : IsSkeleton γ χ) : Monotone χ := by
  intro i j hij
  obtain ⟨k, hk⟩ : ∃ k, j.val = i.val + k := ⟨j.val - i.val, (Nat.add_sub_of_le hij).symm⟩
  have hstep : ∀ d : ℕ, ∀ (hd : i.val + d < n), χ i ≤ χ ⟨i.val + d, hd⟩ := by
    intro d; induction d with
    | zero => intro hd; exact le_of_eq (congrArg χ (Fin.ext (Nat.add_zero i.val).symm))
    | succ d ih =>
      intro hd; have hsub := (h.2 ⟨i.val + (d + 1), hd⟩ (by dsimp only; omega)).1
      rw [(Fin.ext (by dsimp only; omega) :
        (⟨(i.val + (d + 1)) - 1, by omega⟩ : Fin n) = ⟨i.val + d, by omega⟩)] at hsub
      linarith [ih (by omega)]
  exact (congrArg χ (Fin.ext hk) : χ j = χ ⟨i.val + k, hk ▸ j.isLt⟩) ▸ hstep k (hk ▸ j.isLt)

/-- Skeleton for $t$ ($\boldsymbol{\chi} \in \mathcal{R}_n^t$): a skeleton of length $n > 0$ whose
extreme entries span $P_x t = [\chi(0), \chi(n - 1)]$. -/
def IsSkeletonFor (γ : ℝ) (t : Set Plane) {n : ℕ} (χ : Fin n → ℝ) : Prop :=
  ∃ hn : 0 < n, IsSkeleton γ χ ∧
    projX t = Set.Icc (χ ⟨0, hn⟩) (χ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)

theorem isSkeletonFor_def (γ : ℝ) (t : Set Plane) {n : ℕ} (χ : Fin n → ℝ) :
    IsSkeletonFor γ t χ = (∃ hn : 0 < n, IsSkeleton γ χ ∧
      projX t = Set.Icc (χ ⟨0, hn⟩) (χ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) := by rfl
@[simp, grind =] theorem isSkeletonFor_iff {γ : ℝ} {t : Set Plane} {n : ℕ} {χ : Fin n → ℝ} :
    IsSkeletonFor γ t χ ↔ ∃ hn : 0 < n, IsSkeleton γ χ ∧
      projX t = Set.Icc (χ ⟨0, hn⟩) (χ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by rfl

/-- Coordinate precedence $\boldsymbol{\chi} \prec_{i,j}^t \mathbf{s}$:
$t \cap \{p : p_0 \le \chi(l) + i\gamma\} \subseteq s(l) \subseteq \{p : p_0 \le \chi(l) +
j\gamma\}$ for every $l$. -/
def SkelPrec (γ : ℝ) (i j : ℤ) (t : Set Plane) {n : ℕ} (χ : Fin n → ℝ)
    (s : Fin n → Set Plane) : Prop :=
  ∀ l : Fin n, (t ∩ { p : Plane | p 0 ≤ χ l + (i : ℝ) * γ } ⊆ s l) ∧
    (s l ⊆ { p : Plane | p 0 ≤ χ l + (j : ℝ) * γ })

theorem skelPrec_def (γ : ℝ) (i j : ℤ) (t : Set Plane) {n : ℕ} (χ : Fin n → ℝ)
    (s : Fin n → Set Plane) : SkelPrec γ i j t χ s =
      (∀ l : Fin n, (t ∩ { p : Plane | p 0 ≤ χ l + (i : ℝ) * γ } ⊆ s l) ∧
        (s l ⊆ { p : Plane | p 0 ≤ χ l + (j : ℝ) * γ })) := by rfl
@[simp, grind =] theorem skelPrec_iff {γ : ℝ} {i j : ℤ} {t : Set Plane} {n : ℕ} {χ : Fin n → ℝ}
    {s : Fin n → Set Plane} : SkelPrec γ i j t χ s ↔
      ∀ l : Fin n, (t ∩ { p : Plane | p 0 ≤ χ l + (i : ℝ) * γ } ⊆ s l) ∧
        (s l ⊆ { p : Plane | p 0 ≤ χ l + (j : ℝ) * γ }) := by rfl

/-- Anti-net $\mathbf{s} \in \mathcal{A}_n^t$: $n > 0$, $t = s(0) \supseteq \dots \supseteq
s(n - 1)$, and $(s(l), s(l) \setminus s(l + 1)) \in \tau_{\beta'\gamma'}$ for $l + 1 < n$. -/
def IsAntiNet (T : Set Plane) (β' γ' : ℝ) (n : ℕ) (t : Set Plane)
    (s : Fin n → Set Plane) : Prop :=
  ∃ hn : 0 < n, (∀ i j : Fin n, i ≤ j → s j ⊆ s i) ∧ s ⟨0, hn⟩ = t ∧
    ∀ (l : Fin n) (hl : l.val + 1 < n),
      (s l, s l \ s ⟨l.val + 1, hl⟩) ∈ soulFamilyRhoSigma T β' γ'

theorem isAntiNet_def (T : Set Plane) (β' γ' : ℝ) (n : ℕ) (t : Set Plane)
    (s : Fin n → Set Plane) : IsAntiNet T β' γ' n t s =
      (∃ hn : 0 < n, (∀ i j : Fin n, i ≤ j → s j ⊆ s i) ∧ s ⟨0, hn⟩ = t ∧
        ∀ (l : Fin n) (hl : l.val + 1 < n),
          (s l, s l \ s ⟨l.val + 1, hl⟩) ∈ soulFamilyRhoSigma T β' γ') := by rfl
@[simp, grind =] theorem isAntiNet_iff {T : Set Plane} {β' γ' : ℝ} {n : ℕ} {t : Set Plane}
    {s : Fin n → Set Plane} : IsAntiNet T β' γ' n t s ↔
      ∃ hn : 0 < n, (∀ i j : Fin n, i ≤ j → s j ⊆ s i) ∧ s ⟨0, hn⟩ = t ∧
        ∀ (l : Fin n) (hl : l.val + 1 < n),
          (s l, s l \ s ⟨l.val + 1, hl⟩) ∈ soulFamilyRhoSigma T β' γ' := by rfl

/-- Every entry of an anti-net in $\mathcal{A}_n^t$ for $t \in \mathcal{F}_{\beta'}$ belongs to
$\mathcal{F}_{\beta'}$. -/
theorem mem_rhoConvexFamily_of_isAntiNet {T : Set Plane} {β' γ' : ℝ} {n : ℕ} {t : Set Plane}
    {s : Fin n → Set Plane} (ht : t ∈ rhoConvexFamily T β') (hs : IsAntiNet T β' γ' n t s)
    (l : Fin n) : s l ∈ rhoConvexFamily T β' := by
  obtain ⟨hn, hanti, hfirst, hstep⟩ := isAntiNet_iff.mp hs
  by_cases hl0 : l.val = 0
  · rw [(Fin.ext hl0 : l = ⟨0, hn⟩), hfirst]; exact ht
  · let l' : Fin n := ⟨l.val - 1, by omega⟩
    have hl'_lt : l'.val + 1 < n := by dsimp only [l']; omega
    have h_diff := (mem_soulFamilyRho_iff.mp (mem_soulFamilyRhoSigma_iff.mp
      (hstep l' hl'_lt)).1).2.2
    rw [(Fin.ext (by dsimp only [l']; omega) : (⟨l'.val + 1, hl'_lt⟩ : Fin n) = l)] at h_diff
    rwa [Set.sdiff_sdiff_right_self, Set.inter_eq_self_of_subset_right
      (hanti l' l (Fin.le_def.mpr (Nat.sub_le l.val 1)))] at h_diff

/-- Reverse coordinate ordering $\mathbf{s} \succ_{i,j}^t \boldsymbol{\chi}$:
$t \cap \{p : \chi(l) + i\gamma \le p_0\} \subseteq s(l) \subseteq \{p : \chi(l) + j\gamma \le
p_0\}$ for every $l$. -/
def AntiSkelSucc (γ : ℝ) (i j : ℤ) (t : Set Plane) {n : ℕ} (s : Fin n → Set Plane)
    (χ : Fin n → ℝ) : Prop :=
  ∀ l : Fin n, (t ∩ { p : Plane | χ l + (i : ℝ) * γ ≤ p 0 } ⊆ s l) ∧
    (s l ⊆ { p : Plane | χ l + (j : ℝ) * γ ≤ p 0 })

theorem antiSkelSucc_def (γ : ℝ) (i j : ℤ) (t : Set Plane) {n : ℕ} (s : Fin n → Set Plane)
    (χ : Fin n → ℝ) : AntiSkelSucc γ i j t s χ =
      (∀ l : Fin n, (t ∩ { p : Plane | χ l + (i : ℝ) * γ ≤ p 0 } ⊆ s l) ∧
        (s l ⊆ { p : Plane | χ l + (j : ℝ) * γ ≤ p 0 })) := by rfl
@[simp, grind =] theorem antiSkelSucc_iff {γ : ℝ} {i j : ℤ} {t : Set Plane} {n : ℕ}
    {s : Fin n → Set Plane} {χ : Fin n → ℝ} : AntiSkelSucc γ i j t s χ ↔
      ∀ l : Fin n, (t ∩ { p : Plane | χ l + (i : ℝ) * γ ≤ p 0 } ⊆ s l) ∧
        (s l ⊆ { p : Plane | χ l + (j : ℝ) * γ ≤ p 0 }) := by rfl

private theorem isSkeleton_neg_rev {γ : ℝ} {n : ℕ} {χ : Fin n → ℝ} (h : IsSkeleton γ χ) :
    IsSkeleton γ (fun l : Fin n ↦ -χ l.rev) := by
  refine ⟨h.1, fun l hl ↦ ?_⟩
  let l' : Fin n := ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩
  have hm_pos : 0 < l'.rev.val := by rw [Fin.val_rev]; dsimp only [l']; have := l.isLt; omega
  have hstep := h.2 l'.rev hm_pos
  rw [(Fin.ext (by dsimp only [l']; simp only [Fin.val_rev]; have := l.isLt; omega) :
    (⟨l'.rev.val - 1, lt_trans (Nat.sub_lt hm_pos zero_lt_one) l'.rev.isLt⟩ : Fin n) = l.rev)]
    at hstep
  exact ⟨by linarith [hstep.1], by linarith [hstep.2]⟩

/-- Horizontal reflection $I_- \boldsymbol{\chi}(l) = -\chi(n - 1 - l)$ maps skeletons for $I_x t$
bijectively onto skeletons for $t$. -/
theorem isSkeletonFor_reflectX_iff {γ : ℝ} {t : Set Plane} {n : ℕ} {χ : Fin n → ℝ} :
    IsSkeletonFor γ (reflectX '' t) χ ↔ IsSkeletonFor γ t (fun l ↦ -χ l.rev) := by
  rw [isSkeletonFor_iff, isSkeletonFor_iff]
  refine exists_congr fun hn ↦ and_congr
    ⟨isSkeleton_neg_rev, fun h ↦ by simpa using isSkeleton_neg_rev h⟩ ?_
  rw [projX_image_reflectX,
    (Fin.ext (by simp [Fin.val_rev]) : (⟨0, hn⟩ : Fin n).rev = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩),
    (Fin.ext (by simp [Fin.val_rev]; omega) :
      (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).rev = ⟨0, hn⟩)]
  constructor
  · intro heq; ext x; have hx := Set.ext_iff.mp heq (-x)
    simp only [Set.mem_image, neg_eq_iff_eq_neg, exists_eq_right, neg_neg, Set.mem_Icc] at hx ⊢
    exact ⟨fun h ↦ ⟨by linarith [(hx.mp h).2], by linarith [(hx.mp h).1]⟩,
      fun h ↦ hx.mpr ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  · intro heq; rw [heq]; ext x
    simp only [Set.mem_image, Set.mem_Icc, neg_eq_iff_eq_neg, exists_eq_right]
    exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩

/-- Horizontal reflection $I_x \mathbf{s}(l) = I_x(s(n - 1 - l))$ identifies nets for $I_x t$ in
$I_x T$ with anti-nets for $t$ in $T$. -/
theorem isAntiNet_reflectX_iff {T : Set Plane} {β' γ' : ℝ} {n : ℕ} {t : Set Plane}
    {s : Fin n → Set Plane} :
    IsNet (reflectX '' T) β' γ' n (reflectX '' t) s ↔
      IsAntiNet T β' γ' n t (fun l ↦ reflectX '' s l.rev) := by
  rw [isNet_iff, isAntiNet_iff]
  refine exists_congr fun hn ↦ and_congr ?_ (and_congr ?_ ?_)
  · refine ⟨fun hm i j hij ↦ Set.image_mono (hm j.rev i.rev (Fin.rev_le_rev.mpr hij)),
      fun ha i j hij ↦ ?_⟩
    simpa only [Fin.rev_rev, Set.image_subset_image_iff reflectX_injective]
      using ha j.rev i.rev (Fin.rev_le_rev.mpr hij)
  · rw [(Fin.ext (by simp [Fin.val_rev]) :
      (⟨0, hn⟩ : Fin n).rev = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)]
    exact ⟨fun h ↦ by rw [h, image_reflectX_image_reflectX],
      fun h ↦ by rw [← h, image_reflectX_image_reflectX]⟩
  · constructor
    · intro hstep l hl; have hm_pos : 0 < l.rev.val := by rw [Fin.val_rev]; omega
      have hs := hstep l.rev hm_pos
      rw [(Fin.ext (by simp only [Fin.val_rev]; omega) :
        (⟨l.rev.val - 1, lt_trans (Nat.sub_lt hm_pos zero_lt_one) l.rev.isLt⟩ : Fin n) =
          (⟨l.val + 1, hl⟩ : Fin n).rev)] at hs
      have himg := image_reflectX_mem_soulFamilyRhoSigma_iff.mpr hs
      rwa [image_reflectX_image_reflectX, Set.image_sdiff reflectX_injective] at himg
    · intro hstep l hl; have hm_lt : l.rev.val + 1 < n := by rw [Fin.val_rev]; omega
      have hs := hstep l.rev hm_lt
      rw [Fin.rev_rev, (Fin.ext (by simp only [Fin.val_rev]; omega) :
        (⟨l.rev.val + 1, hm_lt⟩ : Fin n).rev =
          ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩),
        ← Set.image_sdiff reflectX_injective, ← image_reflectX_image_reflectX T] at hs
      exact image_reflectX_mem_soulFamilyRhoSigma_iff.mp hs

/-- Horizontal reflection transforms $\boldsymbol{\chi} \prec_{3,5}^{I_x t} \mathbf{s}$ into
$I_x \mathbf{s} \succ_{-3,-5}^t I_- \boldsymbol{\chi}$. -/
theorem antiSkelSucc_reflectX_iff {γ : ℝ} {t : Set Plane} {n : ℕ} {χ : Fin n → ℝ}
    {s : Fin n → Set Plane} :
    SkelPrec γ 3 5 (reflectX '' t) χ s ↔
      AntiSkelSucc γ (-3) (-5) t (fun l ↦ reflectX '' s l.rev) (fun l ↦ -χ l.rev) := by
  rw [skelPrec_iff, antiSkelSucc_iff]
  constructor
  · intro h l; obtain ⟨hlo, hhi⟩ := h l.rev
    refine ⟨fun p ⟨hpt, hp0⟩ ↦ ⟨reflectX p, hlo ⟨⟨p, hpt, rfl⟩, ?_⟩, reflectX_reflectX p⟩, ?_⟩
    · simp only [Set.mem_ofPred_eq, reflectX_coord_zero] at hp0 ⊢; push_cast at hp0 ⊢; linarith
    · rintro _ ⟨q, hqs, rfl⟩; have hq0 := hhi hqs
      simp only [Set.mem_ofPred_eq, reflectX_coord_zero] at hq0 ⊢; push_cast at hq0 ⊢; linarith
  · intro h l; obtain ⟨hlo, hhi⟩ := h l.rev
    dsimp only at hlo hhi; rw [Fin.rev_rev] at hlo hhi
    refine ⟨?_, fun q hqs ↦ ?_⟩
    · rintro _ ⟨⟨p, hpt, rfl⟩, hp0⟩
      obtain ⟨q, hqs, hqp⟩ := hlo ⟨hpt, by
        simp only [Set.mem_ofPred_eq, reflectX_coord_zero] at hp0 ⊢; push_cast at hp0 ⊢; linarith⟩
      rwa [← hqp, reflectX_reflectX]
    · have hq0 := hhi ⟨q, hqs, rfl⟩
      simp only [Set.mem_ofPred_eq, reflectX_coord_zero] at hq0 ⊢; push_cast at hq0 ⊢; linarith

/-! ### 2. Intersection of $\varrho$-convex bodies and the net/anti-net doubling lemma -/

/-- The intersection of any two sets in $\mathcal{F}_\varrho$ whose intersection has nonempty
interior also belongs to $\mathcal{F}_\varrho$. -/
theorem inter_mem_rhoConvexFamily {T : Set Plane} {ρ : ℝ} {A B : Set Plane}
    (hA : A ∈ rhoConvexFamily T ρ) (hB : B ∈ rhoConvexFamily T ρ)
    (hint : (interior (A ∩ B)).Nonempty) : A ∩ B ∈ rhoConvexFamily T ρ := by
  rcases mem_rhoConvexFamily_iff.mp hA with ⟨hA_body, hA_sub, hA_rho⟩
  rcases mem_rhoConvexFamily_iff.mp hB with ⟨hB_body, _, hB_rho⟩
  have hAB_cl : IsClosed (A ∩ B) :=
    (isClosed_of_mem_compactConvexBodies hA_body).inter
      (isClosed_of_mem_compactConvexBodies hB_body)
  refine mem_rhoConvexFamily_iff.mpr
    ⟨mem_compactConvexBodies_iff.mpr
      ⟨(isCompact_of_mem_compactConvexBodies hA_body).inter_right
        (isClosed_of_mem_compactConvexBodies hB_body),
        (convex_of_mem_compactConvexBodies hA_body).inter
          (convex_of_mem_compactConvexBodies hB_body), hint⟩,
      Set.inter_subset_left.trans hA_sub, fun x ⟨hx_fr, hx_intT⟩ ↦ ?_⟩
  have hx_AB : x ∈ A ∩ B := hAB_cl.closure_eq ▸ hx_fr.1
  have hx_nint : x ∉ interior A ∩ interior B := by rw [← interior_inter]; exact hx_fr.2
  by_cases hx_intA : x ∈ interior A
  · rcases isRhoConvexAt_iff.mp (hB_rho x ⟨⟨subset_closure hx_AB.2, fun h ↦ hx_nint ⟨hx_intA, h⟩⟩,
        hx_intT⟩) with ⟨_, D, hD, ε, hε, hxD, hsub⟩
    exact isRhoConvexAt_iff.mpr ⟨hx_fr, D, hD, ε, hε, hxD,
      (Set.inter_subset_inter_right _ Set.inter_subset_right).trans hsub⟩
  · rcases isRhoConvexAt_iff.mp (hA_rho x ⟨⟨subset_closure hx_AB.1, hx_intA⟩, hx_intT⟩) with
      ⟨_, D, hD, ε, hε, hxD, hsub⟩
    exact isRhoConvexAt_iff.mpr ⟨hx_fr, D, hD, ε, hε, hxD,
      (Set.inter_subset_inter_right _ Set.inter_subset_left).trans hsub⟩

private theorem interior_inter_net_antiNet_nonempty {T : Set Plane} {β' γ : ℝ} (hγ : 0 < γ)
    {n : ℕ} {t : Set Plane} {s_plus s_minus : Fin n → Set Plane} {χ : Fin n → ℝ}
    (ht_body : t ∈ compactConvexBodies)
    (hs_plus_fam : ∀ l, s_plus l ∈ rhoConvexFamily T β') (hs_plus_sub : ∀ l, s_plus l ⊆ t)
    (hskel : IsSkeletonFor γ t χ) (hsucc : AntiSkelSucc γ (-3) (-5) t s_minus χ)
    (hprec : SkelPrec γ (-1) 6 t χ s_plus) {a b : Fin n} (hab : χ b - χ a ≤ γ) :
    (interior (s_plus a ∩ s_minus b)).Nonempty := by
  obtain ⟨hn, hχ_skel, hproj⟩ := isSkeletonFor_iff.mp hskel
  let i0 : Fin n := ⟨0, hn⟩; let iL : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  by_cases hcase : (t ∩ { p : Plane | p 0 < χ a - γ }).Nonempty
  · obtain ⟨p₁, hp₁t, hp₁0⟩ := hcase
    have hp₁_proj : p₁ 0 ∈ Set.Icc (χ i0) (χ iL) := hproj ▸ mem_projX_iff.mpr ⟨p₁, hp₁t, rfl⟩
    let x_star : ℝ := max (χ i0) (χ b - (5 / 2) * γ)
    have hχb_le : χ b ≤ χ iL := hχ_skel.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt b.isLt))
    have hχ0_le : χ i0 ≤ χ iL := hχ_skel.monotone (Fin.le_def.mpr (Nat.zero_le _))
    obtain ⟨p_star, hp_star_t, hp_star_0⟩ := mem_projX_iff.mp
      (hproj.symm ▸ ⟨le_max_left _ _, max_le hχ0_le (by linarith)⟩ : x_star ∈ projX t)
    let U : Set Plane := { p : Plane | χ b - 3 * γ < p 0 ∧ p 0 < χ a - γ }
    have hU_open : IsOpen U := isOpen_Ioo.preimage continuous_coord_zero
    obtain ⟨y, hy_int, hyU⟩ := interior_inter_open_nonempty ht_body hU_open ⟨p_star, hp_star_t, by
      change χ b - 3 * γ < p_star 0 ∧ p_star 0 < χ a - γ; rw [hp_star_0]
      exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
        max_lt (lt_of_le_of_lt hp₁_proj.1 hp₁0) (by linarith)⟩⟩
    have hsub : interior t ∩ U ⊆ s_plus a ∩ s_minus b := fun q ⟨hqt, hqU⟩ ↦
      ⟨(hprec a).1 ⟨interior_subset hqt, by
          simp only [Set.mem_ofPred_eq]; push_cast; linarith [hqU.2]⟩,
        (hsucc b).1 ⟨interior_subset hqt, by
          simp only [Set.mem_ofPred_eq]; push_cast; linarith [hqU.1]⟩⟩
    exact ⟨y, interior_maximal hsub (isOpen_interior.inter hU_open) ⟨hy_int, hyU⟩⟩
  · have ht_sub : t ⊆ s_minus b := fun p hpt ↦ (hsucc b).1 ⟨hpt, by
      have hge : χ a - γ ≤ p 0 := not_lt.mp fun hlt ↦ hcase ⟨p, hpt, hlt⟩
      simp only [Set.mem_ofPred_eq]; push_cast; linarith⟩
    rw [Set.inter_eq_self_of_subset_left ((hs_plus_sub a).trans ht_sub)]
    exact interior_nonempty_of_mem_compactConvexBodies
      (mem_rhoConvexFamily_iff.mp (hs_plus_fam a)).1

private theorem net_inter_antiNet_props {T : Set Plane} {β' γ γ' : ℝ} (hγ : 0 < γ)
    {t : Set Plane} (ht : t ∈ rhoConvexFamily T β') {n : ℕ}
    {s_plus s_minus : Fin n → Set Plane} {χ : Fin n → ℝ}
    (hnet : IsNet T β' γ' n t s_plus) (hanti : IsAntiNet T β' γ' n t s_minus)
    (hskel : IsSkeletonFor γ t χ) (hsucc : AntiSkelSucc γ (-3) (-5) t s_minus χ)
    (hprec : SkelPrec γ (-1) 6 t χ s_plus) :
    let u : Fin n → Set Plane := fun l ↦ s_plus l ∩ s_minus l
    forwardDiff u = forwardDiff s_plus ∧ backwardDiff u = backwardDiff s_minus ∧
      seqFullUnion u = t ∧ (∀ l, diamX (u l) ≤ 11 * γ) ∧
      (∀ l, u l ∈ rhoConvexFamily T β') ∧
      (∀ (l : Fin n) (hl : 0 < l.val),
        u l ∩ u ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩ ∈
          rhoConvexFamily T β') ∧
      (∀ l l_bar : Fin n, l < l_bar → AreSeparated (backwardDiff u l) (forwardDiff u l_bar)) := by
  intro u; have ht_body := (mem_rhoConvexFamily_iff.mp ht).1
  obtain ⟨hn, hplus_mono, hplus_last, _⟩ := isNet_iff.mp hnet
  obtain ⟨_, hminus_anti, hminus_first, _⟩ := isAntiNet_iff.mp hanti
  obtain ⟨_, hχ_skel, hproj⟩ := isSkeletonFor_iff.mp hskel
  have hplus_fam := mem_rhoConvexFamily_of_isNet ht hnet
  have hminus_fam := mem_rhoConvexFamily_of_isAntiNet ht hanti
  have hplus_sub : ∀ l, s_plus l ⊆ t := fun l ↦
    hplus_last ▸ hplus_mono l ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      (Fin.le_def.mpr (Nat.le_sub_one_of_lt l.isLt))
  have hminus_sub : ∀ l, s_minus l ⊆ t := fun l ↦
    hminus_first ▸ hminus_anti ⟨0, hn⟩ l (Fin.le_def.mpr (Nat.zero_le l.val))
  have hu_fwd : forwardDiff u = forwardDiff s_plus := by
    funext l; by_cases hl : 0 < l.val
    · let l' : Fin n := ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩
      rw [forwardDiff_of_pos u hl, forwardDiff_of_pos s_plus hl]
      refine (diff_eq_inter_diff_inter ?_
        (hminus_anti l' l (Fin.le_def.mpr (Nat.sub_le l.val 1)))).symm
      intro p ⟨hp_l, hp_nl'⟩
      have hgt : χ l' - γ < p 0 := not_le.mp fun hle ↦ hp_nl' ((hprec l').1
        ⟨hplus_sub l hp_l, by simp only [Set.mem_ofPred_eq]; push_cast; linarith⟩)
      exact (hsucc l).1 ⟨hplus_sub l hp_l, by
        simp only [Set.mem_ofPred_eq]; push_cast; linarith [(hχ_skel.2 l hl).2]⟩
    · rw [forwardDiff_def, forwardDiff_def]; simp [hl]
  have hu_bwd : backwardDiff u = backwardDiff s_minus := by
    funext l; by_cases hl : l.val + 1 < n
    · let l'' : Fin n := ⟨l.val + 1, hl⟩
      rw [backwardDiff_of_lt u hl, backwardDiff_of_lt s_minus hl]
      have h_eq := diff_eq_inter_diff_inter (A := s_minus l) (B := s_minus l'')
        (C := s_plus l) (D := s_plus l'') ?_ (hplus_mono l l'' (Fin.le_def.mpr (Nat.le_succ l.val)))
      · simpa only [u, Set.inter_comm] using h_eq.symm
      · intro p ⟨hp_l, hp_nl''⟩
        have hlt : p 0 < χ l'' - 3 * γ := not_le.mp fun hge ↦ hp_nl'' ((hsucc l'').1
          ⟨hminus_sub l hp_l, by simp only [Set.mem_ofPred_eq]; push_cast; linarith⟩)
        have hstep_l'' := (hχ_skel.2 l'' (Nat.succ_pos l.val)).2
        rw [(Fin.ext (Nat.add_sub_cancel l.val 1) : (⟨l''.val - 1, by omega⟩ : Fin n) = l)]
          at hstep_l''
        exact (hprec l).1 ⟨hminus_sub l hp_l, by simp only [Set.mem_ofPred_eq]; push_cast; linarith⟩
    · rw [backwardDiff_def, backwardDiff_def]; simp [hl]
  refine ⟨hu_fwd, hu_bwd, ?_, ?_, ?_, ?_, ?_⟩
  · refine Set.Subset.antisymm (fun p hp ↦ let ⟨l, hpl⟩ := mem_seqFullUnion_iff.mp hp
        hplus_sub l hpl.1) fun p hpt ↦ ?_
    rw [mem_seqFullUnion_iff]; let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    by_cases hge_last : χ last - 3 * γ ≤ p 0
    · exact ⟨last, hplus_last.symm ▸ hpt, (hsucc last).1
        ⟨hpt, by simp only [Set.mem_ofPred_eq]; push_cast; linarith⟩⟩
    · classical
      let S : Finset (Fin n) := Finset.univ.filter fun l ↦ p 0 ≤ χ l - γ
      have hlast_S : last ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ last, by linarith⟩
      let l₀ : Fin n := S.min' ⟨last, hlast_S⟩
      have hl₀_le : p 0 ≤ χ l₀ - γ := (Finset.mem_filter.mp (S.min'_mem ⟨last, hlast_S⟩)).2
      have hp_proj : p 0 ∈ Set.Icc (χ ⟨0, hn⟩) (χ last) := hproj ▸ mem_projX_iff.mpr ⟨p, hpt, rfl⟩
      have hl₀_pos : 0 < l₀.val := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [(Fin.ext h0 : l₀ = ⟨0, hn⟩)] at hl₀_le; linarith [hp_proj.1]
      let l' : Fin n := ⟨l₀.val - 1, lt_trans (Nat.sub_lt hl₀_pos zero_lt_one) l₀.isLt⟩
      have hgt_l' : χ l' - γ < p 0 := not_le.mp fun hle ↦
        absurd (S.min'_le l' (Finset.mem_filter.mpr ⟨Finset.mem_univ l', hle⟩))
          (not_le.mpr (Fin.lt_def.mpr (Nat.sub_lt hl₀_pos zero_lt_one)))
      have hstep_l₀ : χ l₀ - χ l' ≤ γ := (hχ_skel.2 l₀ hl₀_pos).2
      exact ⟨l₀, (hprec l₀).1 ⟨hpt, by simp only [Set.mem_ofPred_eq]; push_cast; linarith⟩,
        (hsucc l₀).1 ⟨hpt, by simp only [Set.mem_ofPred_eq]; push_cast; linarith⟩⟩
  · intro l; rw [diamX_def]
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    obtain ⟨p, hp, rfl⟩ := mem_projX_iff.mp hx; obtain ⟨q, hq, rfl⟩ := mem_projX_iff.mp hy
    have hp_hi := (hprec l).2 hp.1; have hp_lo := (hsucc l).2 hp.2
    have hq_hi := (hprec l).2 hq.1; have hq_lo := (hsucc l).2 hq.2
    simp only [Set.mem_ofPred_eq] at hp_hi hp_lo hq_hi hq_lo
    push_cast at hp_hi hp_lo hq_hi hq_lo; rw [Real.dist_eq, abs_le]; constructor <;> linarith
  · exact fun l ↦ inter_mem_rhoConvexFamily (hplus_fam l) (hminus_fam l)
      (interior_inter_net_antiNet_nonempty hγ ht_body hplus_fam hplus_sub hskel hsucc hprec
        (by linarith))
  · intro l hl
    let l' : Fin n := ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩
    have hl'_le : l' ≤ l := Fin.le_def.mpr (Nat.sub_le l.val 1)
    have heq : u l ∩ u l' = s_plus l' ∩ s_minus l := by
      ext x; dsimp only [u]; refine ⟨fun ⟨⟨_, hx2⟩, ⟨hx3, _⟩⟩ ↦ ⟨hx3, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ?_⟩
      exact ⟨⟨hplus_mono l' l hl'_le hx1, hx2⟩, ⟨hx1, hminus_anti l' l hl'_le hx2⟩⟩
    rw [heq]
    exact inter_mem_rhoConvexFamily (hplus_fam l') (hminus_fam l)
      (interior_inter_net_antiNet_nonempty hγ ht_body hplus_fam hplus_sub hskel hsucc hprec
        (hχ_skel.2 l hl).2)
  · intro l l_bar hlt
    have hl_lt : l.val + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) l_bar.isLt
    have hl_bar_pos : 0 < l_bar.val := lt_of_le_of_lt (Nat.zero_le l.val) hlt
    let l_next : Fin n := ⟨l.val + 1, hl_lt⟩
    let l_prev : Fin n := ⟨l_bar.val - 1, lt_trans (Nat.sub_lt hl_bar_pos zero_lt_one) l_bar.isLt⟩
    rw [hu_bwd, hu_fwd, backwardDiff_of_lt s_minus hl_lt, forwardDiff_of_pos s_plus hl_bar_pos]
    have h_step : χ l_next - χ l ≤ γ := by
      have hs := (hχ_skel.2 l_next (Nat.succ_pos l.val)).2
      rwa [(Fin.ext (Nat.add_sub_cancel l.val 1) : (⟨l_next.val - 1, by omega⟩ : Fin n) = l)] at hs
    have h_mono : χ l ≤ χ l_prev :=
      hχ_skel.monotone (Fin.le_def.mpr (by dsimp only [l_prev]; have := Fin.lt_def.mp hlt; omega))
    refine areSeparated_of_coord_zero_sep (a := χ l_next - 3 * γ) (b := χ l_prev - γ)
      (by linarith) (fun p hp ↦ le_of_lt (not_le.mp fun hge ↦ hp.2 ((hsucc l_next).1
        ⟨hminus_sub l hp.1, by simp only [Set.mem_ofPred_eq]; push_cast; linarith⟩)))
      (fun q hq ↦ le_of_lt (not_le.mp fun hle ↦ hq.2 ((hprec l_prev).1
        ⟨hplus_sub l_bar hq.1, by simp only [Set.mem_ofPred_eq]; push_cast; linarith⟩)))

/-- Given $t \in \mathcal{F}_\beta$, a net $\mathbf{s}_+ \in \mathcal{N}_n^t$, an anti-net
$\mathbf{s}_- \in \mathcal{A}_n^t$, and a skeleton $\boldsymbol{\chi} \in \mathcal{R}_n^t$ with
$\mathbf{s}_- \succ_{-3,-5}^t \boldsymbol{\chi}$ and
$\boldsymbol{\chi} \prec_{-1,6}^t \mathbf{s}_+$, there exists a population of souls
$\langle \mathbf{t}', \mathbf{t}_1' \rangle \in (\tau_{\beta'\gamma'})^{2n}$ satisfying the
masked-difference dilations, union $t$, horizontal diameter bound $11\gamma$, and endpoint
equalities. -/
theorem exists_soulPopulation_of_net_antiNet_skeleton {T : Set Plane} {β β' γ γ' : ℝ}
    (hβ : 0 < β) (hβ' : β ≤ β') (hγ : 0 < γ) (hγ' : 0 ≤ γ')
    {t : Set Plane} (ht : t ∈ rhoConvexFamily T β) {n : ℕ}
    {s_plus s_minus : Fin n → Set Plane} {χ : Fin n → ℝ}
    (hnet : IsNet T β' γ' n t s_plus) (hanti : IsAntiNet T β' γ' n t s_minus)
    (hskel : IsSkeletonFor γ t χ) (hsucc : AntiSkelSucc γ (-3) (-5) t s_minus χ)
    (hprec : SkelPrec γ (-1) 6 t χ s_plus) :
    ∃ t' t₁' : Fin (2 * n) → Set Plane,
      (∀ k : Fin (2 * n), (t' k, t₁' k) ∈ soulFamilyRhoSigma T β' γ') ∧
      IsSoulPopulation t' t₁' ∧
      SeqDilates (oddMask t₁') (forwardDiff s_plus) ∧
      SeqDilates (evenMask t₁') (backwardDiff s_minus) ∧
      seqFullUnion t' = t ∧ seqDiamX t' ≤ 11 * γ ∧
      firstEntry t' = firstEntry s_plus ∧ lastEntry t' = lastEntry s_minus := by
  have ht_β' := rhoConvexFamily_mono hβ hβ' ht
  obtain ⟨hn, hplus_mono, hplus_last, hplus_step⟩ := isNet_iff.mp hnet
  obtain ⟨_, hminus_anti, hminus_first, hminus_step⟩ := isAntiNet_iff.mp hanti
  let u : Fin n → Set Plane := fun l ↦ s_plus l ∩ s_minus l
  obtain ⟨hu_fwd, hu_bwd, hu_union, hu_diamX, hu_fam, hu_adj_fam, hu_sep⟩ :=
    net_inter_antiNet_props hγ ht_β' hnet hanti hskel hsucc hprec
  let t' : Fin (2 * n) → Set Plane := fun k ↦ u ⟨k.val / 2, by omega⟩
  let t₁' : Fin (2 * n) → Set Plane := fun k ↦
    if k.val % 2 = 0 then forwardDiff t' k else backwardDiff t' k
  have h2n_pos : 0 < 2 * n := by omega
  have hodd_eq : oddMask t₁' = forwardDiff t' := by
    funext k; rcases Nat.mod_two_eq_zero_or_one k.val with hk0 | hk1
    · rw [oddMask_of_mod_eq_zero t₁' hk0]; simp [t₁', hk0]
    · rw [oddMask_of_mod_eq_one t₁' hk1, forwardDiff_of_pos t' (by omega)]
      exact (Set.sdiff_eq_empty.mpr (le_of_eq (congrArg u (Fin.ext (by dsimp only; omega))))).symm
  have heven_eq : evenMask t₁' = backwardDiff t' := by
    funext k; rcases Nat.mod_two_eq_zero_or_one k.val with hk0 | hk1
    · rw [evenMask_of_mod_eq_zero t₁' hk0, backwardDiff_of_lt t' (by have := k.isLt; omega)]
      exact (Set.sdiff_eq_empty.mpr (le_of_eq (congrArg u (Fin.ext (by dsimp only; omega))))).symm
    · rw [evenMask_of_mod_eq_one t₁' hk1]; simp [t₁', hk1]
  have hmem_tau : ∀ k : Fin (2 * n), (t' k, t₁' k) ∈ soulFamilyRhoSigma T β' γ' := by
    intro k; let l : Fin n := ⟨k.val / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one k.val with hk0 | hk1
    · change (u l, t₁' k) ∈ _; rw [show t₁' k = forwardDiff t' k by simp [t₁', hk0]]
      by_cases hk_pos : 0 < k.val
      · have hl_pos : 0 < l.val := by dsimp only [l]; omega
        let l' : Fin n := ⟨l.val - 1, lt_trans (Nat.sub_lt hl_pos zero_lt_one) l.isLt⟩
        have hdiff : forwardDiff t' k = u l \ u l' := by
          rw [forwardDiff_of_pos t' hk_pos]
          exact congrArg (u l \ u ·) (Fin.ext (by dsimp only [l', l]; omega))
        rw [hdiff]
        refine sdiff_pair_mem_soulFamilyRhoSigma (hu_fam l)
          (by rw [Set.sdiff_sdiff_right_self]; exact hu_adj_fam l hl_pos) ?_
        have heq := congrFun hu_fwd l
        rw [forwardDiff_of_pos u hl_pos, forwardDiff_of_pos s_plus hl_pos] at heq
        rw [heq]; exact (mem_soulFamilyRhoSigma_iff.mp (hplus_step l hl_pos)).2
      · rw [(Fin.ext (by dsimp only; omega) : k = ⟨0, h2n_pos⟩), forwardDiff_zero h2n_pos t']
        exact pair_empty_mem_soulFamilyRhoSigma hγ' (hu_fam l)
    · change (u l, t₁' k) ∈ _; rw [show t₁' k = backwardDiff t' k by simp [t₁', hk1]]
      by_cases hk_lt : k.val + 1 < 2 * n
      · have hl_lt : l.val + 1 < n := by dsimp only [l]; omega
        let l'' : Fin n := ⟨l.val + 1, hl_lt⟩
        have hdiff : backwardDiff t' k = u l \ u l'' := by
          rw [backwardDiff_of_lt t' hk_lt]
          exact congrArg (u l \ u ·) (Fin.ext (by dsimp only [l'', l]; omega))
        rw [hdiff]
        have hprev_eq : (⟨l''.val - 1, by omega⟩ : Fin n) = l :=
          Fin.ext (Nat.add_sub_cancel l.val 1)
        refine sdiff_pair_mem_soulFamilyRhoSigma (hu_fam l)
          (by rw [Set.sdiff_sdiff_right_self, Set.inter_comm]
              simpa only [hprev_eq] using hu_adj_fam l'' (Nat.succ_pos l.val)) ?_
        have heq := congrFun hu_bwd l
        rw [backwardDiff_of_lt u hl_lt, backwardDiff_of_lt s_minus hl_lt] at heq
        rw [heq]; exact (mem_soulFamilyRhoSigma_iff.mp (hminus_step l hl_lt)).2
      · rw [backwardDiff_of_ge t' (Nat.le_of_not_lt hk_lt)]
        exact pair_empty_mem_soulFamilyRhoSigma hγ' (hu_fam l)
  have hsoul_seq : IsSoulSeq t' t₁' := isSoulSeq_iff.mpr fun k ↦
    (mem_soulFamilyRho_iff.mp (mem_soulFamilyRhoSigma_iff.mp (hmem_tau k)).1).1
  refine ⟨t', t₁', hmem_tau,
    isSoulPopulation_iff.mpr ⟨isRegularSoulSeq_iff.mpr
      ⟨h2n_pos, ⟨n, two_mul n⟩, hsoul_seq, hodd_eq, heven_eq⟩,
      isConsistentSoulSeq_iff.mpr ⟨hsoul_seq, seqPrec_iff.mpr fun k kb hlt ↦ Or.inr (Or.inl ?_)⟩⟩,
    seqDilates_iff.mpr ⟨fun l ↦ ⟨2 * l.val, by omega⟩,
      fun a b h ↦ Fin.lt_def.mpr (by dsimp only; have := Fin.lt_def.mp h; omega), fun l ↦ ?_,
      fun i hi ↦ ?_⟩,
    seqDilates_iff.mpr ⟨fun l ↦ ⟨2 * l.val + 1, by omega⟩,
      fun a b h ↦ Fin.lt_def.mpr (by dsimp only; have := Fin.lt_def.mp h; omega), fun l ↦ ?_,
      fun i hi ↦ ?_⟩,
    ?_, (seqDiamX_le_iff h2n_pos).mpr fun k ↦ hu_diamX ⟨k.val / 2, by omega⟩, ?_, ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one k.val with hk0 | hk1
    · rw [evenMask_of_mod_eq_zero t₁' hk0]; exact areSeparated_empty_left _
    · rcases Nat.mod_two_eq_zero_or_one kb.val with hkb0 | hkb1
      · let l : Fin n := ⟨k.val / 2, by omega⟩; let lb : Fin n := ⟨kb.val / 2, by omega⟩
        have hlt_l : l < lb :=
          Fin.lt_def.mpr (by dsimp only [l, lb]; have := Fin.lt_def.mp hlt; omega)
        have heven_k : evenMask t₁' k = backwardDiff u l := by
          rw [congrFun heven_eq k,
            backwardDiff_of_lt t' (by have := kb.isLt; have := Fin.lt_def.mp hlt; omega),
            backwardDiff_of_lt u (lt_of_le_of_lt (Nat.succ_le_of_lt hlt_l) lb.isLt)]
          exact congrArg₂ SDiff.sdiff rfl (congrArg u (Fin.ext (by dsimp only [l]; omega)))
        have hodd_kb : oddMask t₁' kb = forwardDiff u lb := by
          rw [congrFun hodd_eq kb, forwardDiff_of_pos t' (lt_of_le_of_lt (Nat.zero_le k.val) hlt),
            forwardDiff_of_pos u (lt_of_le_of_lt (Nat.zero_le l.val) hlt_l)]
          exact congrArg₂ SDiff.sdiff rfl (congrArg u (Fin.ext (by dsimp only [lb]; omega)))
        rw [heven_k, hodd_kb]; exact hu_sep l lb hlt_l
      · rw [oddMask_of_mod_eq_one t₁' hkb1]; exact areSeparated_empty_right _
  · rw [congrFun hodd_eq _, ← hu_fwd]
    by_cases hl_pos : 0 < l.val
    · rw [forwardDiff_of_pos t' (by dsimp only; omega), forwardDiff_of_pos u hl_pos]
      exact congrArg₂ SDiff.sdiff (congrArg u (Fin.ext (Nat.mul_div_right l.val zero_lt_two)))
        (congrArg u (Fin.ext (by dsimp only; omega)))
    · rw [(Fin.ext (by dsimp only; omega) : l = ⟨0, hn⟩)]; simp
  · rcases Nat.mod_two_eq_zero_or_one i.val with hi0 | hi1
    · exact False.elim (hi ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩)
    · exact oddMask_of_mod_eq_one t₁' hi1
  · rw [congrFun heven_eq _, ← hu_bwd]
    by_cases hl_lt : l.val + 1 < n
    · rw [backwardDiff_of_lt t' (by dsimp only; omega), backwardDiff_of_lt u hl_lt]
      exact congrArg₂ SDiff.sdiff (congrArg u (Fin.ext (by dsimp only; omega)))
        (congrArg u (Fin.ext (by dsimp only; omega)))
    · rw [backwardDiff_of_ge t' (by dsimp only; omega),
        backwardDiff_of_ge u (Nat.le_of_not_lt hl_lt)]
  · rcases Nat.mod_two_eq_zero_or_one i.val with hi0 | hi1
    · exact evenMask_of_mod_eq_zero t₁' hi0
    · exact False.elim (hi ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩)
  · rw [← hu_union]; ext p; simp only [mem_seqFullUnion_iff]
    exact ⟨fun ⟨k, hpk⟩ ↦ ⟨⟨k.val / 2, by omega⟩, hpk⟩, fun ⟨l, hpl⟩ ↦
      ⟨⟨2 * l.val, by omega⟩, by simpa only [t', Nat.mul_div_right l.val zero_lt_two] using hpl⟩⟩
  · rw [firstEntry_of_pos h2n_pos, firstEntry_of_pos hn]
    change u ⟨0 / 2, by omega⟩ = s_plus ⟨0, hn⟩
    rw [(Fin.ext rfl : (⟨0 / 2, by omega⟩ : Fin n) = ⟨0, hn⟩)]
    change s_plus ⟨0, hn⟩ ∩ s_minus ⟨0, hn⟩ = s_plus ⟨0, hn⟩
    rw [hminus_first, Set.inter_eq_self_of_subset_left
      (hplus_last ▸ hplus_mono _ _ (Fin.le_def.mpr (Nat.zero_le _)))]
  · rw [lastEntry_of_pos h2n_pos, lastEntry_of_pos hn]
    change u ⟨(2 * n - 1) / 2, by omega⟩ = s_minus ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    rw [(Fin.ext (by dsimp only; omega) :
      (⟨(2 * n - 1) / 2, by omega⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)]
    change s_plus _ ∩ s_minus _ = s_minus _
    rw [hplus_last, Set.inter_eq_self_of_subset_right
      (hminus_first ▸ hminus_anti _ _ (Fin.le_def.mpr (Nat.zero_le _)))]

end Papers.arxiv_2407_03016
