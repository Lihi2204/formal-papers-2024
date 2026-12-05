module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagdeep Singh, Vaidy Sivaraman,
   "Edge-apexing in hereditary classes of graphs", arXiv:2403.09456,
   https://arxiv.org/abs/2403.09456, DOI: https://doi.org/10.1016/j.disc.2024.114234. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09456.ClassificationUtils

/-!
# Small-Order Classification (`n = 5, 6`) and Seed Enumeration

Kernel-verified completeness of the 5- and 6-vertex minimal forbidden induced subgraphs
(Figures `\ref{cograph_5}` and `\ref{cograph_6}`) of Theorem `\ref{cograph_extension}`, together
with reusable chunked step checkers and canonical edge-apex seed catalogs `seeds5` (order 5) and
`seeds6` (order 6).

## Main declarations

- **Step verifiers**: `verifyApexSeedStep`, `verifyForbCatalogStep`, `verifyApexSeedStep_sound`,
  `verifyForbCatalogStep_sound`, `checkSeedGroups`, `exists_iso_seedStep_groups`,
  `exists_iso_catalogStep_groups`.
- **Canonical edge-apex seeds**: `seeds5`, `seeds6`, `exists_iso_seed5_of_prefix_p4`,
  `exists_iso_seed6_of_prefix_p4`.
- **Completeness (`n = 5, 6`)**: `isCatalog5Graph_of_isForbiddenInducedSubgraph`,
  `isCatalog6Graph_of_isForbiddenInducedSubgraph`.

## Formalization Notes: None.
-/

public section

namespace Papers.arxiv_2403_09456

open SimpleGraph

/-! ### 1. Shared Certificate Verifiers and Prefix-Induction Bridges -/

section Verifiers

/-- Precomputed 6-bit-index tuples for `quads 5`. -/
@[expose] def quads5Lit : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1,2,3,7,8,13),  (1,2,4,7,9,14),  (1,3,4,8,9,19),  (2,3,4,13,14,19),  (7,8,9,13,14,19)]

lemma quads5Lit_eq : quads5Lit = quadsIdx 5 := by decide

/-- Prefix-extension base bitmask depending only on seed `m`. -/
@[expose] def fastBaseMask (k m : ℕ) : ℕ :=
  (edgePairs k).foldl
    (fun acc p ↦ if m.testBit (p.1.1 * k + p.2.1)
      then acc ||| (1 <<< (p.1.1 * (k + 1) + p.2.1)) else acc) 0

/-- Top-vertex neighborhood bitmask added to `fastBaseMask k m`. -/
@[expose] def fastTopMask (k base w : ℕ) : ℕ :=
  (List.finRange k).foldl
    (fun acc i ↦ if w.testBit i.1 then acc ||| (1 <<< (i.1 * (k + 1) + k)) else acc) base

lemma fastTopMask_fastBaseMask (k m w : ℕ) :
    fastTopMask k (fastBaseMask k m) w = fastExtendMask k m w := rfl

/-- Verify predicate `p` on `(fastTopMask k base w, c)` across a chunk of certificates starting at
`w`. -/
@[expose] def checkChunkAux (k base : ℕ) (p : ℕ → ℕ → Bool) : ℕ → List ℕ → Bool
  | _, [] => true
  | w, c :: cs => p (fastTopMask k base w) c && checkChunkAux k base p (w + 1) cs

/-- Verify predicate `p` across a list of certificate chunks starting at `w0`. -/
@[expose] def checkChunksAux (k base : ℕ) (p : ℕ → ℕ → Bool) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | w0, cs :: css => checkChunkAux k base p w0 cs && checkChunksAux k base p (w0 + cs.length) css

/-- Total number of certificates in a chunk list. -/
@[expose] def chunksLen : List (List ℕ) → ℕ
  | [] => 0
  | cs :: css => cs.length + chunksLen css

/-- Verify predicate `p` across all `(s, w)` (`s ∈ ss`, `w < n`) using grouped chunks. -/
@[expose] def checkSeedGroups (k n : ℕ) (p : ℕ → ℕ → Bool) :
    List ℕ → List (List (List ℕ)) → Bool
  | [], [] => true
  | s :: ss, css :: csss =>
    (chunksLen css == n && checkChunksAux k (fastBaseMask k s) p 0 css) &&
      checkSeedGroups k n p ss csss
  | _, _ => false

private lemma exists_of_checkChunkAux {k s : ℕ} {p : ℕ → ℕ → Bool} {w0 : ℕ} {cs : List ℕ}
    (h : checkChunkAux k (fastBaseMask k s) p w0 cs = true) {w : ℕ}
    (hlo : w0 ≤ w) (hhi : w < w0 + cs.length) : ∃ c, p (fastExtendMask k s w) c = true := by
  induction cs generalizing w0 with
  | nil => simp at hhi; omega
  | cons c cs ih =>
    dsimp only [checkChunkAux] at h
    rw [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact ⟨c, by simpa only [fastTopMask_fastBaseMask] using h.1⟩
    · exact ih h.2 hgt (by simp only [List.length_cons] at hhi; omega)

private lemma exists_of_checkChunksAux {k s : ℕ} {p : ℕ → ℕ → Bool} {w0 : ℕ}
    {css : List (List ℕ)} (h : checkChunksAux k (fastBaseMask k s) p w0 css = true) {w : ℕ}
    (hlo : w0 ≤ w) (hhi : w < w0 + chunksLen css) :
    ∃ c, p (fastExtendMask k s w) c = true := by
  induction css generalizing w0 with
  | nil => simp [chunksLen] at hhi; omega
  | cons cs css ih =>
    dsimp only [checkChunksAux] at h
    rw [Bool.and_eq_true] at h
    by_cases hlt : w < w0 + cs.length
    · exact exists_of_checkChunkAux h.1 hlo hlt
    · exact ih h.2 (by omega) (by dsimp only [chunksLen] at hhi; omega)

/-- Soundness of `checkSeedGroups`: every `(s, w)` (`s ∈ ss`, `w < n`) passes `p` for some
certificate `c`. -/
theorem forall_of_checkSeedGroups {k n : ℕ} {p : ℕ → ℕ → Bool} {ss : List ℕ}
    {certs : List (List (List ℕ))} (h : checkSeedGroups k n p ss certs = true) :
    ∀ s ∈ ss, ∀ w < n, ∃ c, p (fastExtendMask k s w) c = true := by
  induction ss generalizing certs with
  | nil => intro s hs; cases hs
  | cons s ss ih =>
    cases certs with
    | nil => simp [checkSeedGroups] at h
    | cons css csss =>
      dsimp only [checkSeedGroups] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hlen, hchunks⟩, hrest⟩
      intro s' hs' w hw
      rcases List.mem_cons.mp hs' with rfl | hss
      · exact exists_of_checkChunksAux hchunks (Nat.zero_le w) (by rw [zero_add, hlen]; exact hw)
      · exact ih hrest s' hss w hw

/-- Verify a single edge-apex seed extension certificate `cert` for bitmask `m` on `Fin n`. -/
@[expose] def verifyApexSeedStep (n : ℕ) (seeds : List ℕ) (m cert : ℕ) : Bool :=
  if cert &&& 1 == 0 then checkBadGraph4Code n m (cert >>> 1)
  else
    match seeds[(cert >>> 1) &&& 255]? with
    | some s => checkPermCode n m s (cert >>> 9)
    | none => false

/-- Soundness of `verifyApexSeedStep`: an edge-apex graph `maskToGraph n m` must match a seed. -/
theorem verifyApexSeedStep_sound {n : ℕ} {seeds : List ℕ} {m cert : ℕ}
    (h : verifyApexSeedStep n seeds m cert = true)
    (hea : IsEdgeApexCograph (maskToGraph n m)) :
    ∃ s ∈ seeds, Nonempty (maskToGraph n m ≃g maskToGraph n s) := by
  dsimp only [verifyApexSeedStep] at h
  split_ifs at h with htag
  · exact absurd hea (not_isEdgeApexCograph_of_checkBadGraph4Code h)
  · cases hget : seeds[(cert >>> 1) &&& 255]? with
    | none => simp [hget] at h
    | some s =>
      simp only [hget] at h
      exact ⟨s, List.mem_of_getElem? hget, iso_of_checkPermCode h⟩

/-- Verify a single obstruction catalog certificate `cert` for bitmask `m` on `Fin n`. -/
@[expose] def verifyForbCatalogStep (n : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (cats : List ℕ) (m cert : ℕ) : Bool :=
  let tag := cert &&& 3
  if tag == 0 then checkApexEdge n L m (cert >>> 2)
  else if tag == 1 then checkBadVertex4Code n m (cert >>> 2)
  else if tag == 2 then
    match cats[(cert >>> 2) &&& 63]? with
    | some c => checkPermCode n m c (cert >>> 8)
    | none => false
  else false

/-- Soundness of `verifyForbCatalogStep`: a minimal obstruction matches a catalog mask. -/
theorem verifyForbCatalogStep_sound {n : ℕ} {L : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hL : L = quadsIdx n) {cats : List ℕ} {m cert : ℕ}
    (h : verifyForbCatalogStep n L cats m cert = true)
    (hforb : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) (maskToGraph n m)) :
    ∃ c ∈ cats, Nonempty (maskToGraph n m ≃g maskToGraph n c) := by
  dsimp only [verifyForbCatalogStep] at h
  split_ifs at h with h0 h1 h2
  · exact absurd (isEdgeApexCograph_of_checkApexEdge hL h)
      fun hea ↦ hforb.not_mem ((edgeApexClass_cographClass_iff _).mpr hea)
  · exact absurd hforb (not_isForbidden_of_checkBadVertex4Code h)
  · cases hget : cats[(cert >>> 2) &&& 63]? with
    | none => simp [hget] at h
    | some c =>
      simp only [hget] at h
      exact ⟨c, List.mem_of_getElem? hget, iso_of_checkPermCode h⟩

/-- Every `k`-to-`k+1` extension of `prevSeeds` verified by `checkSeedGroups` lands in
`targetSeeds`. -/
theorem exists_iso_seedStep_groups {k : ℕ} {prevSeeds targetSeeds : List ℕ}
    {certs : List (List (List ℕ))}
    (hall : checkSeedGroups k (2 ^ k) (verifyApexSeedStep (k + 1) targetSeeds) prevSeeds certs =
      true)
    {H : SimpleGraph (Fin (k + 1))} (hea : IsEdgeApexCograph H)
    (hprev : ∃ s ∈ prevSeeds, Nonempty (truncGraph k H ≃g maskToGraph k s)) :
    ∃ s' ∈ targetSeeds, Nonempty (H ≃g maskToGraph (k + 1) s') := by
  obtain ⟨s, hs, ⟨φ⟩⟩ := hprev
  obtain ⟨w, hw, ⟨ψ⟩⟩ := exists_iso_fastExtendMask φ
  obtain ⟨cert, hcert⟩ := forall_of_checkSeedGroups hall s hs w (List.mem_range.mp hw)
  have hea_m : IsEdgeApexCograph (maskToGraph (k + 1) (fastExtendMask k s w)) :=
    (isEdgeApexCograph_iso_iff ψ).mp hea
  obtain ⟨s', hs', ⟨e'⟩⟩ := verifyApexSeedStep_sound hcert hea_m
  exact ⟨s', hs', ⟨ψ.trans e'⟩⟩

/-- Every `k`-to-`k+1` extension of `prevSeeds` verified by `checkSeedGroups` matches `cats` when
minimal forbidden. -/
theorem exists_iso_catalogStep_groups {k : ℕ} {L : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hL : L = quadsIdx (k + 1)) {prevSeeds cats : List ℕ} {certs : List (List (List ℕ))}
    (hall : checkSeedGroups k (2 ^ k) (verifyForbCatalogStep (k + 1) L cats) prevSeeds certs =
      true)
    {H : SimpleGraph (Fin (k + 1))}
    (hforb : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) H)
    (hprev : ∃ s ∈ prevSeeds, Nonempty (truncGraph k H ≃g maskToGraph k s)) :
    ∃ c ∈ cats, Nonempty (H ≃g maskToGraph (k + 1) c) := by
  obtain ⟨s, hs, ⟨φ⟩⟩ := hprev
  obtain ⟨w, hw, ⟨ψ⟩⟩ := exists_iso_fastExtendMask φ
  obtain ⟨cert, hcert⟩ := forall_of_checkSeedGroups hall s hs w (List.mem_range.mp hw)
  have hforb_m : IsForbiddenInducedSubgraph (EdgeApexClass CographClass)
      (maskToGraph (k + 1) (fastExtendMask k s w)) :=
    (isHereditaryGraphClass_edgeApexClass_cographClass.isGraphClass.isForbiddenInducedSubgraph_iff
      ψ).mp hforb
  obtain ⟨c, hc, ⟨e'⟩⟩ := verifyForbCatalogStep_sound hL hcert hforb_m
  exact ⟨c, hc, ⟨ψ.trans e'⟩⟩

/-- Dropping the last vertex preserves `IsEdgeApexCograph`. -/
theorem isEdgeApexCograph_truncGraph_of_isEdgeApexCograph {k : ℕ}
    {G : SimpleGraph (Fin (k + 1))} (hG : IsEdgeApexCograph G) :
    IsEdgeApexCograph (truncGraph k G) := by
  let f : Fin k ↪ Set.range (Fin.castSucc : Fin k → Fin (k + 1)) :=
    ⟨fun i ↦ ⟨Fin.castSucc i, Set.mem_range_self i⟩,
     fun i j hij ↦ Fin.castSucc_injective k (congrArg Subtype.val hij)⟩
  have hsurj : Function.Surjective f := fun ⟨_, i, rfl⟩ ↦ ⟨i, rfl⟩
  let iso : truncGraph k G ≃g G.induce (Set.range (Fin.castSucc : Fin k → Fin (k + 1))) :=
    ⟨Equiv.ofBijective f ⟨f.injective, hsurj⟩, Iff.rfl⟩
  exact (isEdgeApexCograph_iso_iff iso).mpr (hG.induce _)

/-- Prefix invariance: `truncGraph k G` preserves `comap (Fin.castLE _) = pathGraph 4`. -/
theorem comap_truncGraph_eq_pathGraph {k : ℕ} (hk : 4 ≤ k) {G : SimpleGraph (Fin (k + 1))}
    (hG : G.comap (Fin.castLE (Nat.le_succ_of_le hk)) = pathGraph 4) :
    (truncGraph k G).comap (Fin.castLE hk) = pathGraph 4 := hG

/-- Normalize any minimal obstruction of order `n ≥ 4` to `Fin n` with `Fin 4` prefix `pathGraph 4`.
-/
theorem exists_iso_prefix_p4 {n : ℕ} (hn : 4 ≤ n) {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) (hcard : Nat.card V = n) :
    ∃ G₀ : SimpleGraph (Fin n), Nonempty (G ≃g G₀) ∧
      G₀.comap (Fin.castLE hn) = pathGraph 4 ∧
      IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G₀ := by
  have _ : Finite V := finite_of_isForbiddenInducedSubgraph_edgeApexCograph hG
  obtain ⟨p⟩ := not_isCograph_iff.mp fun hc ↦ hG.not_mem ((edgeApexClass_cographClass_iff G).mpr
    (isEdgeApexCograph_of_isCograph hc))
  obtain ⟨e, he⟩ := exists_equiv_of_embedding hn hcard p.toEmbedding
  let G₀ : SimpleGraph (Fin n) := G.comap e
  have hiso : G ≃g G₀ := ⟨e.symm, fun {u v} ↦ by simp [G₀]⟩
  have hG₀ : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G₀ :=
    (isHereditaryGraphClass_edgeApexClass_cographClass.isGraphClass.isForbiddenInducedSubgraph_iff
      hiso).mp hG
  have hpref : G₀.comap (Fin.castLE hn) = pathGraph 4 := by
    ext i j
    change G.Adj (e ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩)
      (e ⟨j.1, Nat.lt_of_lt_of_le j.2 hn⟩) ↔ (pathGraph 4).Adj i j
    rw [he i, he j]
    exact p.map_adj_iff
  exact ⟨G₀, ⟨hiso⟩, hpref, hG₀⟩

/-- A graph `G` on `Fin 5` whose `Fin 4` prefix is `pathGraph 4` has `truncGraph 4 G` isomorphic to
`maskToGraph 4 2114`. -/
theorem truncGraph_four_iso_mask {G : SimpleGraph (Fin 5)}
    (hG : G.comap (Fin.castLE (by omega : 4 ≤ 5)) = pathGraph 4) :
    Nonempty (truncGraph 4 G ≃g maskToGraph 4 2114) := by
  have heq : truncGraph 4 G = pathGraph 4 := hG
  rw [heq, pathGraph_four_eq_maskToGraph]
  exact ⟨Iso.refl⟩

end Verifiers

/-! ### 2. Order-5 Seed Enumeration and Classification (`n = 5`) -/

section OrderFive

/-- Canonical masks of the 8 edge-apex cographs on `Fin 5` extending `pathGraph 4`. -/
@[expose] def seeds5 : List ℕ :=
  [8322,  8338,  8834,  8850,  24722,  25218,  25234,  549522]

private def apexCerts5 : List (List (List ℕ)) :=
  [
   [
    [9244673,  9244675,  9244677,  9244679,  8431109,  9244681,  9244683,  9244685,  8431107,
     300242123230480,  8431113,  310275434679568,  8431111,  309036068179216,  8431117,  9244687]
   ]
  ]

private def forbCerts5 : List (List (List ℕ)) :=
  [
   [
    [4,  4,  40,  40,  4,  76,  4,  76,  40,  4622338,  4,  4622342,  4,  4215558,  4,  4]
   ]
  ]

private lemma apexCerts5_ok :
    checkSeedGroups 4 16 (verifyApexSeedStep 5 seeds5) [2114] apexCerts5 = true := by decide

private lemma forbCerts5_ok :
    checkSeedGroups 4 16 (verifyForbCatalogStep 5 quads5Lit catalog5Masks) [2114] forbCerts5 =
      true := by decide

/-- Every 5-vertex edge-apex cograph extending `pathGraph 4` is isomorphic to a `seeds5` mask. -/
theorem exists_iso_seed5_of_prefix_p4 {H : SimpleGraph (Fin 5)} (hea : IsEdgeApexCograph H)
    (hpref : H.comap (Fin.castLE (by omega : 4 ≤ 5)) = pathGraph 4) :
    ∃ s ∈ seeds5, Nonempty (H ≃g maskToGraph 5 s) :=
  exists_iso_seedStep_groups (k := 4) apexCerts5_ok hea
    ⟨2114, by simp, truncGraph_four_iso_mask hpref⟩

/-- Every 5-vertex minimal forbidden induced subgraph for edge-apex cographs is isomorphic to
`figFive1` or `figFive2` (Figure `\ref{cograph_5}`). -/
theorem isCatalog5Graph_of_isForbiddenInducedSubgraph {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) (hcard : Nat.card V = 5) :
    IsCatalog567Graph G := by
  obtain ⟨G₀, ⟨hiso⟩, hpref, hG₀⟩ := exists_iso_prefix_p4 (by omega : 4 ≤ 5) hG hcard
  obtain ⟨c, hc, ⟨e⟩⟩ := exists_iso_catalogStep_groups (k := 4) quads5Lit_eq forbCerts5_ok
    hG₀ ⟨2114, by simp, truncGraph_four_iso_mask hpref⟩
  have heq : Nonempty (G ≃g maskToGraph 5 c) := ⟨hiso.trans e⟩
  change c ∈ [graphToMask figFive1, graphToMask figFive2] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rw [isCatalog567Graph_def]
  rcases hc with rfl | rfl <;> rw [maskToGraph_graphToMask] at heq
  · exact Or.inl heq
  · exact Or.inr (Or.inl heq)

end OrderFive

/-! ### 3. Order-6 Seed Enumeration and Classification (`n = 6`) -/

section OrderSix

/-- Canonical masks of the 46 edge-apex cographs on `Fin 6` extending `pathGraph 4`. -/
@[expose] def seeds6 : List ℕ :=
  [33026,  33058,  35074,  35106,  164130,  166146,  166178,  8554786,  536903938,  536903970,
   536906018,  537037090,  545425698,  33074,  8423698,  8552722,  8554770,  545425714,  36098,
   36130,  165122,  167170,  8553730,  536907042,  537036066,  537038114,  545426722,  167186,
   8553746,  536907058,  537036082,  537038130,  545426738,  229682,  231730,  537102610,
   537102642,  545491250,  232706,  537103618,  537103650,  545492258,  537103666,  545492274,
   12815666,  549686578]

private def apexCerts6 : List (List (List ℕ)) :=
  [
   [
    [93130753,  93130755,  93130757,  93130759,  92317189,  93130761,  93130763,  93130765,
     92317187,  370628051471632,  92317193,  380661362920720,  92317191,  379421996420368,
     92317197,  93130767],
    [93130769,  93130771,  388222385007888,  93130773,  370630803467536,  388218089442576,
     388218090638608,  93130775,  92317203,  370628051471632,  379424145026320,  380661362920720,
     92317205,  379421996420368,  92317207,  93130777]
   ],
   [
    [78450691,  93130779,  300261454785808,  9247253,  91231259,  300257159220496,  7509013,
     300259576188176,  74716179,  300259307293968,  93130781,  300259575139600,  93130783,
     300257159220496,  93130785,  300261723671824],
    [78450707,  91231263,  91231261,  91231265,  300261455301904,  300257159220496,
     300257160269072,  300259575729424,  300261455367440,  300259307293968,  300259307752720,
     300259575139600,  300261455301904,  300257159220496,  300257160269072,  93130787]
   ],
   [
    [78450693,  370630194769168,  93130789,  93130791,  93130793,  388218089442576,  93130795,
     26038295,  61376539,  370628051471632,  379424140307728,  380661362920720,  93130797,
     379421996420368,  379421992824080,  390559149657360],
    [388222380813584,  61871133,  84744231,  93130799,  370630194769168,  93130801,  17651735,
     93130803,  388222380813584,  370628051930384,  379424140307728,  380661362920720,
     370630194769168,  379421996420368,  379421992824080,  93130805]
   ],
   [
    [78450695,  67967509,  78450727,  67967535,  77637165,  389317596876048,  93130807,
     389320012795152,  77637151,  370628046687504,  379424139709712,  390419524422928,  93130809,
     379421992226064,  379421992226064,  389322160278800],
    [78450709,  61871137,  78450735,  93130811,  370630462606608,  93130813,  389317596876048,
     93130815,  390421940342032,  370628046687504,  379424139709712,  380661358726416,
     370630462606608,  379421992226064,  379421992226064,  93130817]
   ],
   [
    [78450697,  370608719334672,  388200905379088,  389300417006864,  370608719334672,  93130819,
     388200905379088,  93130821,  77637149,  370608719334672,  379404812356880,  389300417006864,
     370608719334672,  379404812356880,  379404812356880,  390399928634640],
    [388200905379088,  370608719334672,  78450737,  78450749,  370608719334672,  86851653,
     93130823,  93130825,  388200905379088,  370608719334672,  379404812356880,  380641762938128,
     370608719334672,  379404812356880,  379404812356880,  93130827]
   ],
   [
    [78450699,  51549205,  78450731,  78450743,  77637163,  388200909573392,  93130829,
     389300422249744,  50911253,  370608724118800,  379404817739024,  380641767132432,  77637175,
     379404816551184,  379404817739024,  389300422249744],
    [388200910769424,  370608724577552,  2971671,  389300421201168,  3319319,  78450759,
     93130831,  93130833,  388200910171408,  370608724577552,  77637191,  389300421201168,
     370608724716816,  379404816551184,  92317265,  93130835]
   ],
   [
    [78450701,  370611140496656,  70078487,  389302837120272,  370611135843600,  78450757,
     389317602118928,  70078537,  77637153,  370628051930384,  379424144952592,  389302837120272,
     370611135843600,  379421996420368,  379421997468944,  390402345143568],
    [78450711,  370611135843600,  78450739,  78450751,  370611135843600,  78450761,  78450769,
     93130837,  390402345143568,  370628047277328,  379424140299536,  380644183051536,
     370611135843600,  379421996420368,  379421992815888,  93130839]
   ],
   [
    [78450703,  370630467849488,  390559149657360,  389322164473104,  370630467915024,
     390417112698128,  389317602118928,  390419529207056,  390421945715984,  370628051930384,
     379424144952592,  389320016989456,  370630467915024,  379421996420368,  379421997468944,
     93130841],
    [78450713,  78450723,  78450741,  78450753,  77637173,  78450763,  78450771,  78450775,
     77637155,  370628051471632,  77637195,  380661362920720,  77637185,  379421996420368,
     77637207,  93130843]
   ]
  ]

private def forbCerts6 : List (List (List ℕ)) :=
  [
   [
    [4,  4,  40,  40,  4,  76,  4,  76,  40,  5930048823546129,  4,  6090581806731537,  4,
     6070751942725905,  4,  4],
    [4,  4,  20581386,  40,  20464906,  14065678,  39225362,  76,  76,  5930048823546129,
     13701902,  6090581806731537,  40,  6070751942725905,  4,  4]
   ],
   [
    [4,  4,  39225354,  40,  4,  39225350,  4,  39225386,  40,  5930048823546129,  4,
     6090581806731537,  4,  6070751942725905,  4,  12198446],
    [4,  4,  40,  40,  6211489448923405,  5930083173863693,  5930083190640909,  14065710,
     39225378,  5930048823546129,  22480934,  6090581806731537,  6211489448923405,
     5930083173863693,  5930083190640909,  4]
   ],
   [
    [40,  46565386,  40,  40,  40,  39225358,  76,  76,  40,  5930048823546129,  38818562,
     6090581806731537,  40,  6070751942725905,  38818586,  11605278],
    [27921418,  40,  40,  40,  4870926,  76,  76,  76,  6231319850981921,  6231319850981921,
     6090616712927777,  6090616712927777,  6090616721316385,  6090616721316385,  13701918,  40]
   ],
   [
    [40,  40,  40,  40,  40,  5930014471184909,  76,  39225390,  40,  5930048823546129,
     39225366,  6090581806731537,  40,  5930014471184909,  39225402,  39225406],
    [40,  40,  40,  40,  6231353587749133,  76,  33983790,  76,  6231319850981921,
     6231319850981921,  6090616712927777,  6090616712927777,  6090616721316385,
     6090616721316385,  11150142,  40]
   ],
   [
    [76,  46565382,  46565390,  4804183199932941,  46565378,  76,  5929739509391629,  76,  76,
     6088417152670213,  39225382,  6088417152670213,  46158614,  6229158944381445,
     5929739509391629,  6229158944381445],
    [43425806,  4804183199928589,  76,  76,  6211214486098189,  76,  76,  76,  44065574,
     6088422521379333,  39225414,  6088422521379333,  6211214486098189,  6070751942725905,
     46158642,  76]
   ],
   [
    [4,  4,  76,  76,  4,  4804114547564813,  4,  39225374,  76,  5930048823546129,
     6090582361596705,  6090582361596705,  4,  4804114547564813,  38818590,  39225398],
    [46565394,  4804183283814669,  76,  4623662,  4,  76,  4,  76,  6251149638457889,
     6251149638457889,  4,  6090581806731537,  4870958,  6070751942725905,  4,  4]
   ],
   [
    [76,  46565418,  76,  46565422,  46565402,  76,  46565406,  76,  76,  6088417152670213,
     6090582361596705,  6090582361596705,  46158650,  6229158944381445,  2777918,
     6229158944381445],
    [76,  43425838,  76,  76,  43425822,  76,  76,  76,  6251149638457889,  6251149638457889,
     39225394,  6088422521379333,  4870974,  6070751942725905,  39225410,  76]
   ],
   [
    [4,  26878510,  26285342,  46565438,  26910750,  6229158944397829,  46565430,
     6229158944397829,  26543406,  6229154650479109,  6248950152648969,  6229154650479109,
     46158654,  6246751129393417,  6248950152648969,  4],
    [4,  4,  40,  40,  4,  76,  4,  76,  40,  5930048823546129,  4,  6090581806731537,  4,
     6070751942725905,  4,  4]
   ]
  ]

private lemma apexCerts6_ok :
    checkSeedGroups 5 32 (verifyApexSeedStep 6 seeds6) seeds5 apexCerts6 = true := by decide

private lemma forbCerts6_ok :
    checkSeedGroups 5 32 (verifyForbCatalogStep 6 quads6Lit catalog6Masks) seeds5 forbCerts6 =
      true := by decide

private lemma quads6Lit_eq_aux : quads6Lit = quadsIdx 6 := quads6Lit_eq

/-- Every 6-vertex edge-apex cograph extending `pathGraph 4` is isomorphic to a `seeds6` mask. -/
theorem exists_iso_seed6_of_prefix_p4 {H : SimpleGraph (Fin 6)} (hea : IsEdgeApexCograph H)
    (hpref : H.comap (Fin.castLE (by omega : 4 ≤ 6)) = pathGraph 4) :
    ∃ s ∈ seeds6, Nonempty (H ≃g maskToGraph 6 s) :=
  exists_iso_seedStep_groups (k := 5) apexCerts6_ok hea
    (exists_iso_seed5_of_prefix_p4 (isEdgeApexCograph_truncGraph_of_isEdgeApexCograph hea)
      (comap_truncGraph_eq_pathGraph (by omega : 4 ≤ 5) hpref))

private theorem isCatalog567Graph_of_mem_catalog6Masks {V : Type} {G : SimpleGraph V}
    {c : ℕ} (hc : c ∈ catalog6Masks) (heq : Nonempty (G ≃g maskToGraph 6 c)) :
    IsCatalog567Graph G := by
  change c ∈ [graphToMask figSix1, graphToMask figSix2, graphToMask figSix3,
    graphToMask figSix4, graphToMask figSix5, graphToMask figSix6, graphToMask figSix7,
    graphToMask figSix8, graphToMask figSix9, graphToMask figSix10, graphToMask figSix11,
    graphToMask figSix12, graphToMask figSix13, graphToMask figSix14, graphToMask figSix15,
    graphToMask figSix16, graphToMask figSix17, graphToMask figSix18] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rw [isCatalog567Graph_def]
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> rw [maskToGraph_graphToMask] at heq
  exacts [
    Or.inr (Or.inr (Or.inl heq)),
    Or.inr (Or.inr (Or.inr (Or.inl heq))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heq)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heq))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heq)))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heq))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heq)))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heq))))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl heq)))))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl heq))))))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl heq)))))))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl heq))))))))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl heq)))))))))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heq))))))))))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heq)))))))))))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heq))))))))))))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heq)))))))))))))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl heq)))))))))))))))))))]

/-- Every 6-vertex minimal forbidden induced subgraph for edge-apex cographs is isomorphic to one
of `figSix1`–`figSix18` (Figure `\ref{cograph_6}`). -/
theorem isCatalog6Graph_of_isForbiddenInducedSubgraph {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) (hcard : Nat.card V = 6) :
    IsCatalog567Graph G := by
  obtain ⟨G₀, ⟨hiso⟩, hpref, hG₀⟩ := exists_iso_prefix_p4 (by omega : 4 ≤ 6) hG hcard
  obtain ⟨c, hc, ⟨e⟩⟩ := exists_iso_catalogStep_groups (k := 5) quads6Lit_eq_aux forbCerts6_ok
    hG₀ (exists_iso_seed5_of_prefix_p4 (isEdgeApexCograph_truncGraph hG₀)
      (comap_truncGraph_eq_pathGraph (by omega : 4 ≤ 5) hpref))
  exact isCatalog567Graph_of_mem_catalog6Masks hc ⟨hiso.trans e⟩

end OrderSix

end Papers.arxiv_2403_09456
