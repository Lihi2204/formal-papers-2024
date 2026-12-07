module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Hetman, "Steiner systems
   S(2,6,121/126), S(2,7,169) based on difference families", arXiv:2401.08274,
   https://arxiv.org/abs/2401.08274. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2401_08274.Defs
public import Papers.arxiv_2401_08274.ShortOrbit231Mod11
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modulo-33 Lift Verification for `(231, 11, 11, 1)` Short-Orbit Relative Difference Families

Internal helper module proving `mod33_aligned_pair_false`: any aligned pair `(w₀, w₁)` of
`11`-element multisets over `ZMod 33` lifting `v1Base` with `ZMod 3` sum-of-squares in `{43, 45}`
cannot satisfy the cyclic `(231, 11, 11, 1)` relative difference family autocorrelation identities.

## Main declarations

- `mod33_aligned_pair_false`.

## Source correspondence

Internal helper for `Papers.arxiv_2401_08274.ShortOrbit231` (`arXiv:2401.08274`,
`main.tex` line 37).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_08274

open ZMod
open scoped Finset

section ShortOrbit231Mod33
open NatTree

private def tree33 : NatTree :=
  (B 1907940203 (B 1440175469 (B 1296374891 (B 1161112749 (B 777426093 (B 709160077 (B 691463565
  (B 673539501 (B 565505197 (B 547827149 N N) N) (B 690283693 N N)) (B 698785197 (B 691481997 (B
  691479725 N N) N) (B 699722829 N N))) (B 768138381 (B 767225261 (B 759633293 (B 750083405 N N)
  N) (B 767878221 N N)) (B 775466093 (B 768159117 (B 768140717 N N) N) (B 777313357 N N)))) (B
  885347661 (B 834985325 (B 833398093 (B 785814701 (B 784880749 N N) N) (B 834184301 N N)) (B
  850142253 (B 842573133 (B 836181389 N N) N) (B 851074189 N N))) (B 908749901 (B 894784813 (B
  894768429 (B 892001325 N N) N) (B 901442893 N N)) (B 1159259533 (B 1151804333 (B 910595149 N
  N) N) (B 1159259565 N N))))) (B 1237806509 (B 1228332205 (B 1188113005 (B 1170434925 (B
  1168567981 (B 1161243789 N N) N) (B 1176955757 N N)) (B 1228201389 (B 1227303821 (B 1226386861
  N N) N) (B 1228219531 N N))) (B 1235692429 (B 1234888013 (B 1228484045 (B 1228481901 N N) N)
  (B 1235658125 N N)) (B 1236720779 (B 1236718989 (B 1235824013 N N) N) (B 1236724843 N N)))) (B
  1287199821 (B 1246962509 (B 1245223789 (B 1245113517 (B 1244325485 N N) N) (B 1246141357 N N))
  (B 1255465613 (B 1254527885 (B 1246962797 N N) N) (B 1286169773 N N))) (B 1295345069 (B
  1294656365 (B 1294525579 (B 1288131949 N N) N) (B 1295328397 N N)) (B 1295475885 (B 1295455565
  N N) (B 1296262253 N N)))))) (B 1370152237 (B 1312205645 (B 1304761677 (B 1302913933 (B
  1302780845 (B 1302767021 (B 1296503917 N N) N) (B 1302897771 N N)) (B 1303964811 (B 1303714701
  (B 1302914381 N N) N) (B 1303981165 N N))) (B 1310370605 (B 1304878189 (B 1304763789 (B
  1304763533 N N) N) (B 1305695533 N N)) (B 1311436109 (B 1311419757 (B 1311304557 N N) N) (B
  1312185517 N N)))) (B 1321659245 (B 1314182029 (B 1312466029 (B 1312347437 (B 1312347245 N N)
  N) (B 1313135533 N N)) (B 1320723501 (B 1319658573 (B 1314332045 N N) N) (B 1320854349 N N)))
  (B 1361765229 (B 1322720397 (B 1322570605 (B 1321903245 N N) N) (B 1354308685 N N)) (B
  1368974221 (B 1364545101 (B 1363367021 N N) N) (B 1369907821 N N))))) (B 1381574061 (B
  1379574859 (B 1372918891 (B 1371987085 (B 1370172813 (B 1370155597 N N) N) (B 1372134733 N N))
  (B 1379312525 (B 1379294381 (B 1373070957 N N) N) (B 1379445901 N N))) (B 1380506733 (B
  1380490347 (B 1379589453 (B 1379576941 N N) N) (B 1380506445 N N)) (B 1381422187 (B 1381325901
  (B 1381309293 N N) N) (B 1381573773 N N)))) (B 1430723917 (B 1390037645 (B 1389030829 (B
  1389007981 (B 1381723821 N N) N) (B 1389644717 N N)) (B 1423396173 (B 1423003213 (B 1398311853
  N N) N) (B 1429675405 N N))) (B 1438161997 (B 1438061453 (B 1436197709 (B 1431538957 N N) N)
  (B 1438061645 N N)) (B 1438292813 (B 1438178379 N N) (B 1440159053 N N))))))) (B 1841765483 (B
  1782934093 (B 1773609835 (B 1706484365 (B 1455838093 (B 1447466093 (B 1446548333 (B 1445619053
  N N) N) (B 1447613293 N N)) (B 1497847085 (B 1457050541 (B 1456900749 N N) N) (B 1505284941 N
  N))) (B 1722213485 (B 1715937933 (B 1715023245 (B 1714892173 N N) N) (B 1721427309 N N)) (B
  1764287661 (B 1763369837 (B 1763271597 N N) N) (B 1772543373 N N)))) (B 1780915341 (B
  1774529709 (B 1773853293 (B 1773743531 (B 1773740941 N N) N) (B 1773872301 N N)) (B 1774808237
  (B 1774789485 (B 1774787501 N N) N) (B 1775592301 N N))) (B 1781179501 (B 1781062989 (B
  1781062797 (B 1781062541 N N) N) (B 1781065067 N N)) (B 1782113421 (B 1781982347 (B 1781869165
  N N) N) (B 1782932077 N N))))) (B 1832326509 (B 1790633325 (B 1789305965 (B 1783046989 (B
  1783045165 (B 1783028363 N N) N) (B 1783049099 N N)) (B 1790483563 (B 1790241357 (B 1789566285
  N N) N) (B 1790632813 N N))) (B 1792353133 (B 1791306605 (B 1791288461 (B 1791158925 N N) N)
  (B 1791416909 N N)) (B 1831412619 (B 1830362221 (B 1823937709 N N) N) (B 1831525517 N N)))) (B
  1840702347 (B 1834591661 (B 1832477867 (B 1832459371 (B 1832328075 N N) N) (B 1833489325 N N))
  (B 1840569739 (B 1840553131 (B 1839782765 N N) N) (B 1840700523 N N))) (B 1840999853 (B
  1840831339 (B 1840718955 (B 1840718699 N N) N) (B 1840833643 N N)) (B 1841748843 (B 1841634411
  N N) (B 1841748875 N N)))))) (B 1858544269 (B 1849238381 (B 1849072525 (B 1842010765 (B
  1841896557 (B 1841894541 (B 1841767275 N N) N) (B 1841896587 N N)) (B 1848157259 (B 1848155245
  (B 1842048429 N N) N) (B 1848302157 N N))) (B 1849105229 (B 1849089165 (B 1849089099 (B
  1849088907 N N) N) (B 1849092683 N N)) (B 1849221995 (B 1849123725 (B 1849107565 N N) N) (B
  1849222251 N N)))) (B 1851073643 (B 1850172749 (B 1850139787 (B 1850119117 (B 1849372045 N N)
  N) (B 1850158219 N N)) (B 1850305677 (B 1850272653 (B 1850266445 N N) N) (B 1850827341 N N)))
  (B 1857627213 (B 1857463115 (B 1851204491 (B 1851090253 N N) N) (B 1857609101 N N)) (B
  1857723499 (B 1857720941 N N) (B 1858399085 N N))))) (B 1900483659 (B 1890931821 (B 1859592877
  (B 1859443597 (B 1859426955 (B 1858678221 N N) N) (B 1859556013 N N)) (B 1867027565 (B
  1859855789 (B 1859705773 N N) N) (B 1867686509 N N))) (B 1899549549 (B 1898668941 (B
  1898519437 (B 1898390413 N N) N) (B 1899322219 N N)) (B 1900352843 (B 1899682635 (B 1899568237
  N N) N) (B 1900366925 N N)))) (B 1906877325 (B 1901679725 (B 1901417549 (B 1900743309 (B
  1900498189 N N) N) (B 1901550955 N N)) (B 1906744205 (B 1905829005 (B 1901679757 N N) N) (B
  1906777485 N N))) (B 1907791021 (B 1907712621 (B 1906909803 (B 1906891885 N N) N) (B
  1907713165 N N)) (B 1907827565 (B 1907809387 N N) (B 1907841613 N N)))))))) (B 2394237293 (B
  1992723117 (B 1922737197 (B 1916217965 (B 1908857963 (B 1907971149 (B 1907956811 (B 1907956619
  (B 1907956557 N N) N) (B 1907958635 N N)) (B 1908741485 (B 1908596109 (B 1908071019 N N) N) (B
  1908757805 N N))) (B 1909939341 (B 1909023597 (B 1908872043 (B 1908857995 N N) N) (B
  1909677165 N N)) (B 1916181387 (B 1916068717 (B 1914346349 N N) N) (B 1916200077 N N)))) (B
  1917244491 (B 1917115243 (B 1916345485 (B 1916331147 (B 1916312683 N N) N) (B 1916349037 N N))
  (B 1917129773 (B 1917117613 (B 1917115277 N N) N) (B 1917227947 N N))) (B 1917375085 (B
  1917358731 (B 1917265069 (B 1917246315 N N) N) (B 1917373293 N N)) (B 1918290829 (B 1917391757
  (B 1917377419 N N) N) (B 1918329997 N N))))) (B 1974016813 (B 1965513325 (B 1925784973 (B
  1925614925 (B 1924813677 (B 1924584301 N N) N) (B 1925763725 N N)) (B 1926665133 (B 1926402957
  (B 1926402925 N N) N) (B 1926685869 N N))) (B 1967592525 (B 1966562123 (B 1966429549 (B
  1965759341 N N) N) (B 1967493965 N N)) (B 1972986445 (B 1968526669 (B 1967606381 N N) N) (B
  1974016621 N N)))) (B 1975999917 (B 1975051661 (B 1974166381 (B 1974131277 (B 1974017069 N N)
  N) (B 1974787501 N N)) (B 1975850157 (B 1975848013 (B 1975817325 N N) N) (B 1975983467 N N)))
  (B 1984222029 (B 1983419021 (B 1983402861 (B 1976896589 N N) N) (B 1984073069 N N)) (B
  1984371629 (B 1984224365 N N) (B 1984374157 N N)))))) (B 2369479853 (B 2318869323 (B
  2303269515 (B 2266670093 (B 2250826573 (B 2193959245 (B 1992854413 N N) N) (B 2260149325 N N))
  (B 2300255085 (B 2292914829 (B 2285591469 N N) N) (B 2301942701 N N))) (B 2311529099 (B
  2310609739 (B 2310593165 (B 2310333357 N N) N) (B 2311395725 N N)) (B 2317949741 (B 2317820781
  (B 2316885069 N N) N) (B 2318853005 N N)))) (B 2329207181 (B 2326307915 (B 2319915373 (B
  2319786571 (B 2319150509 N N) N) (B 2326209133 N N)) (B 2326472013 (B 2326469965 (B 2326436685
  N N) N) (B 2328029837 N N))) (B 2369182603 (B 2359909293 (B 2359892621 (B 2333645901 N N) N)
  (B 2361070413 N N)) (B 2369344621 (B 2369313421 (B 2369311405 N N) N) (B 2369460909 N N)))))
  (B 2384125005 (B 2377702283 (B 2376950925 (B 2370411373 (B 2370395019 (B 2370392909 N N) N) (B
  2376375469 N N)) (B 2377603661 (B 2377589645 (B 2377589643 N N) N) (B 2377605485 N N))) (B
  2378654349 (B 2377720715 (B 2377718925 (B 2377718411 N N) N) (B 2378636139 N N)) (B 2378919085
  (B 2378896301 (B 2378785421 N N) N) (B 2379569773 N N)))) (B 2386092941 (B 2385961835 (B
  2385846891 (B 2385058635 (B 2384910989 N N) N) (B 2385959787 N N)) (B 2386091147 (B 2386074797
  (B 2386072205 N N) N) (B 2386092907 N N))) (B 2393414477 (B 2393170541 (B 2387008363 (B
  2386240651 N N) N) (B 2393298221 N N)) (B 2393562221 (B 2393559917 N N) (B 2394202733 N
  N))))))) (B 2520177579 (B 2452317293 (B 2444696171 (B 2436307565 (B 2395268269 (B 2394482093
  (B 2394462829 (B 2394348109 N N) N) (B 2394495597 N N)) (B 2435408523 (B 2435406733 (B
  2395399309 N N) N) (B 2435635821 N N))) (B 2443910221 (B 2442730093 (B 2437597805 (B
  2436324525 N N) N) (B 2443663949 N N)) (B 2444680043 (B 2444663981 (B 2444547469 N N) N) (B
  2444694637 N N)))) (B 2445740653 (B 2444939661 (B 2444829613 (B 2444827499 (B 2444794763 N N)
  N) (B 2444844173 N N)) (B 2445595501 (B 2444956013 (B 2444944269 N N) N) (B 2445595755 N N)))
  (B 2446812589 (B 2445857419 (B 2445745035 (B 2445742989 N N) N) (B 2445857709 N N)) (B
  2452167531 (B 2452118669 (B 2452054381 N N) N) (B 2452300653 N N))))) (B 2501485229 (B
  2454117259 (B 2453101645 (B 2453068397 (B 2452936045 (B 2452921485 N N) N) (B 2453068907 N N))
  (B 2453218187 (B 2453212237 (B 2453197453 N N) N) (B 2454115181 N N))) (B 2461588653 (B
  2454267051 (B 2454227885 (B 2454119563 N N) N) (B 2460506957 N N)) (B 2463554733 (B 2462485613
  (B 2462358411 N N) N) (B 2470747053 N N)))) (B 2511770733 (B 2504477293 (B 2503414893 (B
  2502384557 (B 2501614189 N N) N) (B 2504330093 N N)) (B 2510889901 (B 2510771021 (B 2509970061
  N N) N) (B 2511032717 N N))) (B 2519096461 (B 2512555181 (B 2512034701 (B 2511789197 N N) N)
  (B 2518195053 N N)) (B 2519276461 (B 2519161197 N N) (B 2520011725 N N)))))) (B 2965064301 (B
  2862273837 (B 2528547469 (B 2521222285 (B 2520961901 (B 2520343213 (B 2520189549 N N) N) (B
  2521078923 N N)) (B 2521394637 (B 2521357741 (B 2521243021 N N) N) (B 2528385933 N N))) (B
  2839239277 (B 2837142125 (B 2796233549 (B 2529465261 N N) N) (B 2839220909 N N)) (B 2847611755
  (B 2846561101 (B 2840268941 N N) N) (B 2862128493 N N)))) (B 2913653613 (B 2906198893 (B
  2888651149 (B 2863455341 (B 2863063917 N N) N) (B 2896908717 N N)) (B 2907394957 (B 2906348173
  (B 2906200717 N N) N) (B 2913540715 N N))) (B 2922060653 (B 2920995661 (B 2914720909 (B
  2913687917 N N) N) (B 2921911181 N N)) (B 2930170701 (B 2923093133 N N) (B 2930283597 N N)))))
  (B 3039383949 (B 2987955085 (B 2980797069 (B 2979601037 (B 2971341421 (B 2965981805 N N) N) (B
  2980647309 N N)) (B 2981548939 (B 2981435789 (B 2980799117 N N) N) (B 2981679755 N N))) (B
  2989923245 (B 2989022059 (B 2989020237 (B 2988907149 N N) N) (B 2989808013 N N)) (B 2998180749
  (B 2997279885 (B 2990050157 N N) N) (B 3038468205 N N)))) (B 3064353901 (B 3056034445 (B
  3047609005 (B 3047512429 (B 3040283277 N N) N) (B 3047756397 N N)) (B 3063454573 (B 3057029805
  (B 3056917131 N N) N) (B 3064206509 N N))) (B 3113832589 (B 3066204845 (B 3065289645 (B
  3065269165 N N) N) (B 3066317741 N N)) (B 3124007821 (B 3123106445 N N) (B 3124925869 N
  N)))))))))

@[inline]
private def all6 (f : ℕ → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5

@[inline]
private def all3Lo (f : ℕ → Bool) : Bool :=
  f 0 && f 1 && f 2

@[inline]
private def all3Hi (f : ℕ → Bool) : Bool :=
  f 3 && f 4 && f 5

@[inline] private def optA : ℕ → ℕ | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 0 | _ => 1
@[inline] private def optB : ℕ → ℕ | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | _ => 2
@[inline] private def next3 : ℕ → ℕ | 0 => 1 | 1 => 2 | _ => 0
@[inline] private def m3_1 : ℕ → ℕ | 0 => 1 | 1 => 0 | _ => 2
@[inline] private def m3_3 : ℕ → ℕ | 0 => 0 | 1 => 2 | _ => 1
@[inline] private def m3_4 : ℕ → ℕ | 0 => 1 | 1 => 0 | _ => 2
@[inline] private def m3_5 : ℕ → ℕ | 0 => 2 | 1 => 1 | _ => 0
@[inline] private def m3_9 : ℕ → ℕ | 0 => 0 | 1 => 2 | _ => 1

@[inline]
private def cntVal (q1 q2 v : ℕ) : ℕ :=
  (if q1 == v then 1 else 0) + (if q2 == v then 1 else 0)

@[inline]
private def cntEq (a1 a2 b1 b2 : ℕ) : ℕ :=
  (if a1 == b1 then 1 else 0) + (if a1 == b2 then 1 else 0) +
  (if a2 == b1 then 1 else 0) + (if a2 == b2 then 1 else 0)

@[inline]
private def cntWrap (a1 a2 b1 b2 : ℕ) : ℕ :=
  (if a1 == next3 b1 then 1 else 0) + (if a1 == next3 b2 then 1 else 0) +
  (if a2 == next3 b1 then 1 else 0) + (if a2 == next3 b2 then 1 else 0)

private def check33Body (isA : Bool) (c0 usq c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) : Bool :=
  if isA && (c0 != 11 && c0 != 13) then true
  else if !isA && (c0 != 15 && c0 != 17) then true
  else if usq != 43 && usq != 45 then true
  else if c1 > 7 then true
  else if c2 > 7 then true
  else if c3 > 6 then true
  else if c4 > 7 then true
  else if c5 > 7 then true
  else if c6 > 6 then true
  else if c7 > 7 then true
  else if c8 > 7 then true
  else if c9 > 6 then true
  else if isA then
    let key := c0 + 32 * (c1 + 8 * (c2 + 8 * (c3 + 8 * (c4 +
      8 * (c5 + 8 * (c6 + 8 * (c7 + 8 * (c8 + 8 * c9))))))))
    tree33.mem key
  else
    let key := (28 - c0) + 32 * ((7 - c1) + 8 * ((7 - c2) + 8 * ((6 - c3) + 8 * ((7 - c4) +
      8 * ((7 - c5) + 8 * ((6 - c6) + 8 * ((7 - c7) + 8 * ((7 - c8) + 8 * (6 - c9)))))))))
    !(tree33.mem key)

private lemma check33Body_true {c0 usq c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ}
    (hc0 : c0 = 11 ∨ c0 = 13) (hus : usq = 43 ∨ usq = 45)
    (h1 : c1 ≤ 7) (h2 : c2 ≤ 7) (h3 : c3 ≤ 6) (h4 : c4 ≤ 7) (h5 : c5 ≤ 7)
    (h6 : c6 ≤ 6) (h7 : c7 ≤ 7) (h8 : c8 ≤ 7) (h9 : c9 ≤ 6)
    (hchk : check33Body true c0 usq c1 c2 c3 c4 c5 c6 c7 c8 c9 = true) :
    tree33.mem (c0 + 32 * (c1 + 8 * (c2 + 8 * (c3 + 8 * (c4 +
      8 * (c5 + 8 * (c6 + 8 * (c7 + 8 * (c8 + 8 * c9))))))))) = true := by
  unfold check33Body at hchk
  have hc0f : (c0 != 11 && c0 != 13) = false := by rcases hc0 with rfl | rfl <;> decide
  have husf : (usq != 43 && usq != 45) = false := by rcases hus with rfl | rfl <;> decide
  simpa [hc0f, husf, show ¬(c1 > 7) by omega, show ¬(c2 > 7) by omega,
    show ¬(c3 > 6) by omega, show ¬(c4 > 7) by omega, show ¬(c5 > 7) by omega,
    show ¬(c6 > 6) by omega, show ¬(c7 > 7) by omega, show ¬(c8 > 7) by omega,
    show ¬(c9 > 6) by omega] using hchk

private lemma check33Body_false {c0 usq c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ}
    (hc0 : c0 = 15 ∨ c0 = 17) (hus : usq = 43 ∨ usq = 45)
    (h1 : c1 ≤ 7) (h2 : c2 ≤ 7) (h3 : c3 ≤ 6) (h4 : c4 ≤ 7) (h5 : c5 ≤ 7)
    (h6 : c6 ≤ 6) (h7 : c7 ≤ 7) (h8 : c8 ≤ 7) (h9 : c9 ≤ 6)
    (hchk : check33Body false c0 usq c1 c2 c3 c4 c5 c6 c7 c8 c9 = true) :
    tree33.mem ((28 - c0) + 32 * ((7 - c1) + 8 * ((7 - c2) + 8 * ((6 - c3) +
      8 * ((7 - c4) + 8 * ((7 - c5) + 8 * ((6 - c6) + 8 * ((7 - c7) +
      8 * ((7 - c8) + 8 * (6 - c9)))))))))) = false := by
  unfold check33Body at hchk
  have hc0f : (c0 != 15 && c0 != 17) = false := by rcases hc0 with rfl | rfl <;> decide
  have husf : (usq != 43 && usq != 45) = false := by rcases hus with rfl | rfl <;> decide
  simpa [hc0f, husf, show ¬(c1 > 7) by omega, show ¬(c2 > 7) by omega,
    show ¬(c3 > 6) by omega, show ¬(c4 > 7) by omega, show ¬(c5 > 7) by omega,
    show ¬(c6 > 6) by omega, show ¬(c7 > 7) by omega, show ¬(c8 > 7) by omega,
    show ¬(c9 > 6) by omega] using hchk

private def check33Lift (isA : Bool) (d1 d3 d4 d5 d9 : ℕ) : Bool :=
  let q1a := optA d1; let q1b := optB d1
  let q3a := optA d3; let q3b := optB d3
  let q4a := optA d4; let q4b := optB d4
  let q5a := optA d5; let q5b := optB d5
  let q9a := optA d9; let q9b := optB d9
  let c0 := 11 + (if q1a == q1b then 2 else 0) + (if q3a == q3b then 2 else 0) +
    (if q4a == q4b then 2 else 0) + (if q5a == q5b then 2 else 0) +
    (if q9a == q9b then 2 else 0)
  let r1a := m3_1 q1a; let r1b := m3_1 q1b
  let r3a := m3_3 q3a; let r3b := m3_3 q3b
  let r4a := m3_4 q4a; let r4b := m3_4 q4b
  let r5a := m3_5 q5a; let r5b := m3_5 q5b
  let r9a := m3_9 q9a; let r9b := m3_9 q9b
  let u0 := 1 + cntVal r1a r1b 0 + cntVal r3a r3b 0 + cntVal r4a r4b 0 +
    cntVal r5a r5b 0 + cntVal r9a r9b 0
  let u1 := cntVal r1a r1b 1 + cntVal r3a r3b 1 + cntVal r4a r4b 1 +
    cntVal r5a r5b 1 + cntVal r9a r9b 1
  let u2 := 11 - u0 - u1
  let usq := u0 * u0 + u1 * u1 + u2 * u2
  let c1 := cntVal q1a q1b 0 + cntEq q4a q4b q3a q3b + cntEq q5a q5b q4a q4b
  let c2 := cntVal q9a q9b 2 + cntEq q3a q3b q1a q1b + cntEq q5a q5b q3a q3b
  let c3 := cntWrap q1a q1b q9a q9b + cntVal q3a q3b 0 + cntEq q4a q4b q1a q1b
  let c4 := cntVal q4a q4b 0 + cntEq q5a q5b q1a q1b + cntEq q9a q9b q5a q5b
  let c5 := cntWrap q3a q3b q9a q9b + cntVal q5a q5b 0 + cntEq q9a q9b q4a q4b
  let c6 := cntVal q5a q5b 2 + cntWrap q4a q4b q9a q9b + cntEq q9a q9b q3a q3b
  let c7 := cntVal q4a q4b 2 + cntWrap q1a q1b q5a q5b + cntWrap q5a q5b q9a q9b
  let c8 := cntVal q3a q3b 2 + cntWrap q1a q1b q4a q4b + cntEq q9a q9b q1a q1b
  let c9 := cntWrap q1a q1b q3a q3b + cntWrap q3a q3b q5a q5b + cntVal q9a q9b 0
  check33Body isA c0 usq c1 c2 c3 c4 c5 c6 c7 c8 c9

private theorem t_33A_0 :
    all6 (fun d3 => all6 (fun d4 => all6 (fun d5 => all6 (check33Lift true 0 d3 d4 d5)))) = true :=
  by decide
private theorem t_33A_1 :
    all6 (fun d3 => all6 (fun d4 => all6 (fun d5 => all6 (check33Lift true 1 d3 d4 d5)))) = true :=
  by decide
private theorem t_33A_2 :
    all6 (fun d3 => all6 (fun d4 => all6 (fun d5 => all6 (check33Lift true 2 d3 d4 d5)))) = true :=
  by decide
private theorem t_33A_3 :
    all6 (fun d3 => all6 (fun d4 => all6 (fun d5 => all6 (check33Lift true 3 d3 d4 d5)))) = true :=
  by decide
private theorem t_33A_4 :
    all6 (fun d3 => all6 (fun d4 => all6 (fun d5 => all6 (check33Lift true 4 d3 d4 d5)))) = true :=
  by decide
private theorem t_33A_5 :
    all6 (fun d3 => all6 (fun d4 => all6 (fun d5 => all6 (check33Lift true 5 d3 d4 d5)))) = true :=
  by decide

private theorem t_33B_0_lo :
    all3Lo (fun d3 => all6 (fun d4 => all6 (fun d5 => all6 (check33Lift false 0 d3 d4 d5)))) =
      true := by decide
private theorem t_33B_0_hi :
    all3Hi (fun d3 => all6 (fun d4 => all6 (fun d5 => all6 (check33Lift false 0 d3 d4 d5)))) =
      true := by decide
private theorem t_33B_1_lo :
    all3Lo (fun d3 => all6 (fun d4 => all6 (fun d5 => all6 (check33Lift false 1 d3 d4 d5)))) =
      true := by decide
private theorem t_33B_1_hi :
    all3Hi (fun d3 => all6 (fun d4 => all6 (fun d5 => all6 (check33Lift false 1 d3 d4 d5)))) =
      true := by decide
private theorem t_33B_2_lo :
    all3Lo (fun d3 => all6 (fun d4 => all6 (fun d5 => all6 (check33Lift false 2 d3 d4 d5)))) =
      true := by decide
private theorem t_33B_2_hi :
    all3Hi (fun d3 => all6 (fun d4 => all6 (fun d5 => all6 (check33Lift false 2 d3 d4 d5)))) =
      true := by decide
private theorem t_33B_3_lo :
    all3Lo (fun d3 => all6 (fun d4 => all6 (fun d5 => all6 (check33Lift false 3 d3 d4 d5)))) =
      true := by decide
private theorem t_33B_3_hi :
    all3Hi (fun d3 => all6 (fun d4 => all6 (fun d5 => all6 (check33Lift false 3 d3 d4 d5)))) =
      true := by decide
private theorem t_33B_4_lo :
    all3Lo (fun d3 => all6 (fun d4 => all6 (fun d5 => all6 (check33Lift false 4 d3 d4 d5)))) =
      true := by decide
private theorem t_33B_4_hi :
    all3Hi (fun d3 => all6 (fun d4 => all6 (fun d5 => all6 (check33Lift false 4 d3 d4 d5)))) =
      true := by decide
private theorem t_33B_5_lo :
    all3Lo (fun d3 => all6 (fun d4 => all6 (fun d5 => all6 (check33Lift false 5 d3 d4 d5)))) =
      true := by decide
private theorem t_33B_5_hi :
    all3Hi (fun d3 => all6 (fun d4 => all6 (fun d5 => all6 (check33Lift false 5 d3 d4 d5)))) =
      true := by decide

private lemma all6_apply {f : ℕ → Bool} (hf : all6 f = true) {x : ℕ} (hx : x < 6) :
    f x = true := by
  interval_cases x <;> simp_all [all6]

private lemma all3_apply {f : ℕ → Bool} (hlo : all3Lo f = true) (hhi : all3Hi f = true)
    {x : ℕ} (hx : x < 6) : f x = true := by
  interval_cases x <;> simp_all [all3Lo, all3Hi]

private lemma check33A_all {d1 d3 d4 d5 d9 : ℕ} (h1 : d1 < 6) (h3 : d3 < 6) (h4 : d4 < 6)
    (h5 : d5 < 6) (h9 : d9 < 6) : check33Lift true d1 d3 d4 d5 d9 = true := by
  have ht : all6 (fun d3 => all6 (fun d4 => all6 (fun d5 =>
      all6 (check33Lift true d1 d3 d4 d5)))) = true := by
    interval_cases d1
    · exact t_33A_0
    · exact t_33A_1
    · exact t_33A_2
    · exact t_33A_3
    · exact t_33A_4
    · exact t_33A_5
  exact all6_apply (all6_apply (all6_apply (all6_apply ht h3) h4) h5) h9

private lemma check33B_all {d1 d3 d4 d5 d9 : ℕ} (h1 : d1 < 6) (h3 : d3 < 6) (h4 : d4 < 6)
    (h5 : d5 < 6) (h9 : d9 < 6) : check33Lift false d1 d3 d4 d5 d9 = true := by
  have ht : all6 (fun d4 => all6 (fun d5 => all6 (check33Lift false d1 d3 d4 d5))) = true := by
    interval_cases d1
    · exact all3_apply t_33B_0_lo t_33B_0_hi h3
    · exact all3_apply t_33B_1_lo t_33B_1_hi h3
    · exact all3_apply t_33B_2_lo t_33B_2_hi h3
    · exact all3_apply t_33B_3_lo t_33B_3_hi h3
    · exact all3_apply t_33B_4_lo t_33B_4_hi h3
    · exact all3_apply t_33B_5_lo t_33B_5_hi h3
  exact all6_apply (all6_apply (all6_apply ht h4) h5) h9

private lemma split_two_nat {a b c : ℕ} (h : a + b + c = 2) :
    ∃ d : ℕ, d < 6 ∧
      ∀ (y x : ZMod 33),
        (if y = x then a else 0) + (if y = x + 11 then b else 0) +
          (if y = x + 22 then c else 0) =
          (if y = x + 11 * (optA d : ZMod 33) then 1 else 0) +
          (if y = x + 11 * (optB d : ZMod 33) then 1 else 0) := by
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> (try omega)
  · have hc : c = 2 := by omega
    subst hc
    refine ⟨2, by decide, fun y x ↦ ?_⟩
    simp only [optA, optB, Nat.cast_ofNat]
    have h22 : (11 * 2 : ZMod 33) = 22 := by decide
    rw [h22]; split_ifs <;> omega
  · have hc : c = 1 := by omega
    subst hc
    refine ⟨5, by decide, fun y x ↦ ?_⟩
    simp only [optA, optB, Nat.cast_one, mul_one, Nat.cast_ofNat]
    have h22 : (11 * 2 : ZMod 33) = 22 := by decide
    rw [h22]; split_ifs <;> omega
  · have hc : c = 0 := by omega
    subst hc
    refine ⟨1, by decide, fun y x ↦ ?_⟩
    simp only [optA, optB, Nat.cast_one, mul_one]
    split_ifs <;> omega
  · have hc : c = 1 := by omega
    subst hc
    refine ⟨4, by decide, fun y x ↦ ?_⟩
    simp only [optA, optB, Nat.cast_zero, mul_zero, add_zero, Nat.cast_ofNat]
    have h22 : (11 * 2 : ZMod 33) = 22 := by decide
    rw [h22]; split_ifs <;> omega
  · have hc : c = 0 := by omega
    subst hc
    refine ⟨3, by decide, fun y x ↦ ?_⟩
    simp only [optA, optB, Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one]
    split_ifs <;> omega
  · have hc : c = 0 := by omega
    subst hc
    refine ⟨0, by decide, fun y x ↦ ?_⟩
    simp only [optA, optB, Nat.cast_zero, mul_zero, add_zero]
    split_ifs <;> omega

private lemma fiber11_eq (idx : ℕ) (hidx : idx < 11) :
    Finset.univ.filter (fun y : ZMod 33 ↦ ZMod.castHom (show 11 ∣ 33 by decide) (ZMod 11) y =
      (idx : ZMod 11)) = {(idx : ZMod 33), (idx : ZMod 33) + 11, (idx : ZMod 33) + 22} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  have hy33 : y.val < 33 := ZMod.val_lt y
  have hy_eq : y = (y.val : ZMod 33) := (ZMod.natCast_zmod_val y).symm
  have hpi : ZMod.castHom (show 11 ∣ 33 by decide) (ZMod 11) y = (y.val : ZMod 11) := by
    rw [hy_eq, map_natCast, hy_eq]; simp
  rw [hpi, ZMod.natCast_eq_natCast_iff']
  have hdiv : y.val = 11 * (y.val / 11) + y.val % 11 := (Nat.div_add_mod y.val 11).symm
  have hq3 : y.val / 11 < 3 := by omega
  have hidx_mod : idx % 11 = idx := Nat.mod_eq_of_lt hidx
  rw [hidx_mod]
  constructor
  · intro hm
    have hy_val : y.val = 11 * (y.val / 11) + idx := by omega
    rw [hy_eq, hy_val]
    interval_cases hq : y.val / 11
    · left; push_cast; ring
    · right; left; push_cast; ring
    · right; right; push_cast; ring
  · rintro (rfl | rfl | rfl)
    · have : ((idx : ZMod 33)).val = idx := ZMod.val_natCast_of_lt (by omega)
      rw [this, hidx_mod]
    · have : ((idx : ZMod 33) + 11).val = idx + 11 := by
        have h : ((idx : ZMod 33) + 11) = ((idx + 11 : ℕ) : ZMod 33) := by push_cast; rfl
        rw [h, ZMod.val_natCast_of_lt (by omega)]
      rw [this]; omega
    · have : ((idx : ZMod 33) + 22).val = idx + 22 := by
        have h : ((idx : ZMod 33) + 22) = ((idx + 22 : ℕ) : ZMod 33) := by push_cast; rfl
        rw [h, ZMod.val_natCast_of_lt (by omega)]
      rw [this]; omega

private lemma fiber11_distinct (idx : ℕ) (_hidx : idx < 11) :
    (idx : ZMod 33) ≠ (idx : ZMod 33) + 11 ∧
    (idx : ZMod 33) ≠ (idx : ZMod 33) + 22 ∧
    (idx : ZMod 33) + 11 ≠ (idx : ZMod 33) + 22 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have : (11 : ZMod 33) = 0 := by linear_combination -h
    exact absurd this (by decide)
  · intro h; have : (22 : ZMod 33) = 0 := by linear_combination -h
    exact absurd this (by decide)
  · intro h; have : (11 : ZMod 33) = 0 := by linear_combination -h
    exact absurd this (by decide)

private lemma zmod33_fiber_decomp (g : ZMod 33 → ℕ) (y : ZMod 33) :
    g y = ∑ idx : Fin 11,
      ((if y = (idx.1 : ZMod 33) then g (idx.1 : ZMod 33) else 0) +
       (if y = (idx.1 : ZMod 33) + 11 then g ((idx.1 : ZMod 33) + 11) else 0) +
       (if y = (idx.1 : ZMod 33) + 22 then g ((idx.1 : ZMod 33) + 22) else 0)) := by
  let π := ZMod.castHom (show 11 ∣ 33 by decide) (ZMod 11)
  let idx₀ : Fin 11 := ⟨(π y).val, ZMod.val_lt _⟩
  have hy_mem : y ∈ Finset.univ.filter (fun z : ZMod 33 ↦ π z = (idx₀.1 : ZMod 11)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx₀, ZMod.natCast_zmod_val]
  have hsingle : ∀ idx : Fin 11,
      ((if y = (idx.1 : ZMod 33) then g (idx.1 : ZMod 33) else 0) +
       (if y = (idx.1 : ZMod 33) + 11 then g ((idx.1 : ZMod 33) + 11) else 0) +
       (if y = (idx.1 : ZMod 33) + 22 then g ((idx.1 : ZMod 33) + 22) else 0)) =
      if idx = idx₀ then g y else 0 := by
    intro idx
    have hd := fiber11_distinct idx.1 idx.2
    have hfib := fiber11_eq idx.1 idx.2
    by_cases h : idx = idx₀
    · rw [← h] at hy_mem
      rw [h, ite_eq_left rfl, ← h]
      rw [hfib, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy_mem
      rcases hy_mem with rfl | rfl | rfl
      · simp [hd.1, hd.2.1]
      · simp [hd.1.symm, hd.2.2]
      · simp [hd.2.1.symm, hd.2.2.symm]
    · rw [ite_eq_right h]
      have hne : y ∉ Finset.univ.filter (fun z : ZMod 33 ↦ π z = (idx.1 : ZMod 11)) := by
        intro hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        apply h
        apply Fin.ext
        have : (idx.1 : ZMod 11) = (idx₀.1 : ZMod 11) := by
          dsimp [idx₀]; rw [ZMod.natCast_zmod_val, ← hm]
        simpa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt idx.2,
          Nat.mod_eq_of_lt idx₀.2] using this
      rw [hfib, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hne
      push Not at hne
      simp [hne.1, hne.2.1, hne.2.2]
  rw [Finset.sum_congr rfl fun idx _ ↦ hsingle idx, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _)]

private lemma pair_diff_zero {a b s : ℕ} (_ha : a < 11) (_hb : b < 11)
    (hπ : (a : ZMod 11) ≠ (b : ZMod 11) + (s : ZMod 11)) (qa qb : ℕ) :
    ((b : ZMod 33) + 11 * (qb : ZMod 33) + (s : ZMod 33) =
      (a : ZMod 33) + 11 * (qa : ZMod 33)) → False := by
  intro h
  have h11 := congrArg (ZMod.castHom (show 11 ∣ 33 by decide) (ZMod 11)) h
  have h11z : ZMod.castHom (show 11 ∣ 33 by decide) (ZMod 11) 11 = 0 := by decide
  simp only [map_add, map_mul, map_natCast, h11z, zero_mul, add_zero] at h11
  exact hπ h11.symm

private lemma pair_diff_nowrap {a b s : ℕ} (ha : a < 11) (_hb : b < 11) (_hs : s < 11)
    (hab : a = b + s) {qa qb : ℕ} (hqa : qa < 3) (hqb : qb < 3) :
    ((b : ZMod 33) + 11 * (qb : ZMod 33) + (s : ZMod 33) =
      (a : ZMod 33) + 11 * (qa : ZMod 33)) ↔ qa = qb := by
  have hl : ((b : ZMod 33) + 11 * (qb : ZMod 33) + (s : ZMod 33)) =
      ((a + 11 * qb : ℕ) : ZMod 33) := by
    push_cast; rw [hab]; push_cast; ring
  have hr : ((a : ZMod 33) + 11 * (qa : ZMod 33)) = ((a + 11 * qa : ℕ) : ZMod 33) := by
    push_cast; rfl
  rw [hl, hr, ZMod.natCast_eq_natCast_iff']
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private lemma pair_diff_wrap {a b s : ℕ} (ha : a < 11) (_hb : b < 11) (_hs : s < 11)
    (hab : a + 11 = b + s) {qa qb : ℕ} (hqa : qa < 3) (hqb : qb < 3) :
    ((b : ZMod 33) + 11 * (qb : ZMod 33) + (s : ZMod 33) =
      (a : ZMod 33) + 11 * (qa : ZMod 33)) ↔ qa = next3 qb := by
  have hl : ((b : ZMod 33) + 11 * (qb : ZMod 33) + (s : ZMod 33)) =
      ((a + 11 * (qb + 1) : ℕ) : ZMod 33) := by
    have : b + 11 * qb + s = a + 11 * (qb + 1) := by omega
    norm_cast at *
    linear_combination congrArg (Nat.cast (R := ZMod 33)) this
  have hr : ((a : ZMod 33) + 11 * (qa : ZMod 33)) = ((a + 11 * qa : ℕ) : ZMod 33) := by
    push_cast; rfl
  rw [hl, hr, ZMod.natCast_eq_natCast_iff']
  rw [Nat.mod_eq_of_lt (by omega : a + 11 * qa < 33)]
  interval_cases qb <;> simp only [next3]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show a + 11 * (2 + 1) = a + 33 by ring, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : a < 33)]; omega

private lemma sum_zmod33_list_sum {α : Type*} (l : List α) (f : α → ZMod 33 → ℕ) :
    ∑ y : ZMod 33, (l.map fun a ↦ f a y).sum = (l.map fun a ↦ ∑ y : ZMod 33, f a y).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.sum_add_distrib, ih]

private lemma sum_filter_zmod33_list_sum {α : Type*} (S : Finset (ZMod 33))
    (l : List α) (f : α → ZMod 33 → ℕ) :
    ∑ y ∈ S, (l.map fun a ↦ f a y).sum = (l.map fun a ↦ ∑ y ∈ S, f a y).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.sum_add_distrib, ih]

private lemma nat_mul_list_sum {α : Type*} (a : ℕ) (l : List α) (g : α → ℕ) :
    a * (l.map g).sum = (l.map fun q ↦ a * g q).sum := by
  induction l with
  | nil => simp
  | cons q l ih => simp [mul_add, ih]

private lemma list_sum_mul_list_sum (l₁ l₂ : List (ZMod 33))
    (f g : ZMod 33 → ℕ) :
    (l₁.map f).sum * (l₂.map g).sum =
      (l₁.map fun p ↦ (l₂.map fun q ↦ f p * g q).sum).sum := by
  induction l₁ with
  | nil => simp
  | cons p l₁ ih =>
    rw [List.map_cons, List.sum_cons, add_mul, nat_mul_list_sum, ih, List.map_cons, List.sum_cons]

private lemma sum_list_corr {xs : List (ZMod 33)} {w : ZMod 33 → ℕ}
    (hw : ∀ y, w y = (xs.map fun x ↦ if y = x then 1 else 0).sum) (s : ZMod 33) :
    ∑ y : ZMod 33, w (y + s) * w y =
      (xs.map fun p ↦ (xs.map fun q ↦ if q + s = p then 1 else 0).sum).sum := by
  calc
    ∑ y : ZMod 33, w (y + s) * w y
        = ∑ y : ZMod 33, (xs.map fun p ↦ if y + s = p then 1 else 0).sum *
            (xs.map fun q ↦ if y = q then 1 else 0).sum :=
          Finset.sum_congr rfl fun y _ ↦ by rw [hw (y + s), hw y]
    _ = ∑ y : ZMod 33, (xs.map fun p ↦ (xs.map fun q ↦
            (if y + s = p then 1 else 0) * (if y = q then 1 else 0)).sum).sum :=
          Finset.sum_congr rfl fun y _ ↦ list_sum_mul_list_sum xs xs _ _
    _ = (xs.map fun p ↦ ∑ y : ZMod 33, (xs.map fun q ↦
            (if y + s = p then 1 else 0) * (if y = q then 1 else 0)).sum).sum :=
          sum_zmod33_list_sum xs _
    _ = (xs.map fun p ↦ (xs.map fun q ↦ ∑ y : ZMod 33,
            (if y + s = p then 1 else 0) * (if y = q then 1 else 0)).sum).sum := by
          refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
          exact sum_zmod33_list_sum xs
            (fun q y ↦ (if y + s = p then 1 else 0) * (if y = q then 1 else 0))
    _ = (xs.map fun p ↦ (xs.map fun q ↦ if q + s = p then 1 else 0).sum).sum := by
          refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
          refine congrArg List.sum (List.map_congr_left fun q _ ↦ ?_)
          have hterm : ∀ y : ZMod 33,
              (if y + s = p then 1 else 0) * (if y = q then 1 else 0) =
              if y = q then (if q + s = p then 1 else 0) else 0 := by
            intro y; by_cases hy : y = q <;> simp [hy]
          rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_univ _)]

private lemma sum_filter_list_eq {xs : List (ZMod 33)} {w : ZMod 33 → ℕ}
    (hw : ∀ y, w y = (xs.map fun x ↦ if y = x then 1 else 0).sum)
    (π₃ : ZMod 33 →+ ZMod 3) (a : ZMod 3) :
    ∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦ π₃ y = a), w y =
      (xs.map fun x ↦ if π₃ x = a then 1 else 0).sum := by
  calc
    ∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦ π₃ y = a), w y
        = ∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦ π₃ y = a),
            (xs.map fun x ↦ if y = x then 1 else 0).sum :=
          Finset.sum_congr rfl fun y _ ↦ hw y
    _ = (xs.map fun x ↦ ∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦ π₃ y = a),
          if y = x then 1 else 0).sum := sum_filter_zmod33_list_sum _ xs _
    _ = (xs.map fun x ↦ if π₃ x = a then 1 else 0).sum := by
          congr 1; refine List.map_congr_left fun x _ ↦ ?_
          by_cases hx : π₃ x = a
          · rw [ite_eq_left hx, Finset.sum_ite_eq', ite_eq_left (by simp [hx])]
          · rw [ite_eq_right hx, Finset.sum_ite_eq', ite_eq_right (by simp [hx])]

private lemma optA_lt3 {d : ℕ} (hd : d < 6) : optA d < 3 := by
  interval_cases d <;> decide

private lemma optB_lt3 {d : ℕ} (hd : d < 6) : optB d < 3 := by
  interval_cases d <;> decide

private def xs33q (q1a q1b q3a q3b q4a q4b q5a q5b q9a q9b : ℕ) : List (ZMod 33) :=
  [ ((0 : ℕ) : ZMod 33) + 11 * ((0 : ℕ) : ZMod 33),
    ((1 : ℕ) : ZMod 33) + 11 * (q1a : ZMod 33), ((1 : ℕ) : ZMod 33) + 11 * (q1b : ZMod 33),
    ((3 : ℕ) : ZMod 33) + 11 * (q3a : ZMod 33), ((3 : ℕ) : ZMod 33) + 11 * (q3b : ZMod 33),
    ((4 : ℕ) : ZMod 33) + 11 * (q4a : ZMod 33), ((4 : ℕ) : ZMod 33) + 11 * (q4b : ZMod 33),
    ((5 : ℕ) : ZMod 33) + 11 * (q5a : ZMod 33), ((5 : ℕ) : ZMod 33) + 11 * (q5b : ZMod 33),
    ((9 : ℕ) : ZMod 33) + 11 * (q9a : ZMod 33), ((9 : ℕ) : ZMod 33) + 11 * (q9b : ZMod 33) ]

private lemma mod33_diff_zero (s a b qa qb : ℕ) (_hs : s < 11) (ha : a < 11) (hb : b < 11)
    (hne : (a : ZMod 11) ≠ (b : ZMod 11) + (s : ZMod 11)) :
    (if (b : ZMod 33) + 11 * (qb : ZMod 33) + (s : ZMod 33) =
      (a : ZMod 33) + 11 * (qa : ZMod 33) then 1 else 0) = 0 := by
  rw [ite_eq_right]; exact pair_diff_zero ha hb hne qa qb

private lemma mod33_diff_nowrap (s a b qa qb : ℕ) (hs : s < 11) (ha : a < 11) (hb : b < 11)
    (hab : a = b + s) (hqa : qa < 3) (hqb : qb < 3) :
    (if (b : ZMod 33) + 11 * (qb : ZMod 33) + (s : ZMod 33) =
      (a : ZMod 33) + 11 * (qa : ZMod 33) then 1 else 0) =
    if qa == qb then 1 else 0 := by
  have hrw := pair_diff_nowrap ha hb hs hab hqa hqb
  by_cases h1 :
      (b : ZMod 33) + 11 * (qb : ZMod 33) + (s : ZMod 33) =
        (a : ZMod 33) + 11 * (qa : ZMod 33)
  · have h2 : qa = qb := hrw.mp h1
    simp [h1, h2]
  · have h2 : qa ≠ qb := fun h0 ↦ h1 (hrw.mpr h0)
    simp [h1, h2]

private lemma mod33_diff_wrap (s a b qa qb : ℕ) (hs : s < 11) (ha : a < 11) (hb : b < 11)
    (hab : a + 11 = b + s) (hqa : qa < 3) (hqb : qb < 3) :
    (if (b : ZMod 33) + 11 * (qb : ZMod 33) + (s : ZMod 33) =
      (a : ZMod 33) + 11 * (qa : ZMod 33) then 1 else 0) =
    if qa == next3 qb then 1 else 0 := by
  have hrw := pair_diff_wrap ha hb hs hab hqa hqb
  by_cases h1 :
      (b : ZMod 33) + 11 * (qb : ZMod 33) + (s : ZMod 33) =
        (a : ZMod 33) + 11 * (qa : ZMod 33)
  · have h2 : qa = next3 qb := hrw.mp h1
    simp [h1, h2]
  · have h2 : qa ≠ next3 qb := fun h0 ↦ h1 (hrw.mpr h0)
    simp [h1, h2]

private lemma mod33_next0 (q : ℕ) (hq : q < 3) : (0 == next3 q) = (q == 2) := by
  interval_cases q <;> decide

private lemma mod33_cntVal_eq (a b v : ℕ) :
    cntVal a b v = (if a == v then 1 else 0) + (if b == v then 1 else 0) := rfl

private lemma mod33_cntEq_eq (a₁ a₂ b₁ b₂ : ℕ) :
    cntEq a₁ a₂ b₁ b₂ = (if a₁ == b₁ then 1 else 0) + (if a₁ == b₂ then 1 else 0) +
      (if a₂ == b₁ then 1 else 0) + (if a₂ == b₂ then 1 else 0) := rfl

private lemma mod33_cntWrap_eq (a₁ a₂ b₁ b₂ : ℕ) :
    cntWrap a₁ a₂ b₁ b₂ = (if a₁ == next3 b₁ then 1 else 0) +
      (if a₁ == next3 b₂ then 1 else 0) + (if a₂ == next3 b₁ then 1 else 0) +
      (if a₂ == next3 b₂ then 1 else 0) := rfl

private lemma mod33_xs_c19 {w : ZMod 33 → ℕ} {q1a q1b q3a q3b q4a q4b q5a q5b q9a q9b : ℕ}
    (hq1a : q1a < 3) (hq1b : q1b < 3) (hq3a : q3a < 3) (hq3b : q3b < 3)
    (hq4a : q4a < 3) (hq4b : q4b < 3) (hq5a : q5a < 3) (hq5b : q5b < 3)
    (hq9a : q9a < 3) (hq9b : q9b < 3)
    (hw : ∀ y, w y = ((xs33q q1a q1b q3a q3b q4a q4b q5a q5b q9a q9b).map
      fun x ↦ if y = x then 1 else 0).sum) :
    (∑ y : ZMod 33, w (y + 1) * w y) =
      cntVal q1a q1b 0 + cntEq q4a q4b q3a q3b + cntEq q5a q5b q4a q4b ∧
    (∑ y : ZMod 33, w (y + 2) * w y) =
      cntVal q9a q9b 2 + cntEq q3a q3b q1a q1b + cntEq q5a q5b q3a q3b ∧
    (∑ y : ZMod 33, w (y + 3) * w y) =
      cntWrap q1a q1b q9a q9b + cntVal q3a q3b 0 + cntEq q4a q4b q1a q1b ∧
    (∑ y : ZMod 33, w (y + 4) * w y) =
      cntVal q4a q4b 0 + cntEq q5a q5b q1a q1b + cntEq q9a q9b q5a q5b ∧
    (∑ y : ZMod 33, w (y + 5) * w y) =
      cntWrap q3a q3b q9a q9b + cntVal q5a q5b 0 + cntEq q9a q9b q4a q4b ∧
    (∑ y : ZMod 33, w (y + 6) * w y) =
      cntVal q5a q5b 2 + cntWrap q4a q4b q9a q9b + cntEq q9a q9b q3a q3b ∧
    (∑ y : ZMod 33, w (y + 7) * w y) =
      cntVal q4a q4b 2 + cntWrap q1a q1b q5a q5b + cntWrap q5a q5b q9a q9b ∧
    (∑ y : ZMod 33, w (y + 8) * w y) =
      cntVal q3a q3b 2 + cntWrap q1a q1b q4a q4b + cntEq q9a q9b q1a q1b ∧
    (∑ y : ZMod 33, w (y + 9) * w y) =
      cntWrap q1a q1b q3a q3b + cntWrap q3a q3b q5a q5b + cntVal q9a q9b 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (1 : ZMod 33) = ((1 : ℕ) : ZMod 33) by simp, sum_list_corr hw]
    dsimp only [xs33q]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    simp (discharger :=
      first
      | decide | exact Nat.zero_lt_three
      | exact hq1a | exact hq1b | exact hq3a | exact hq3b
      | exact hq4a | exact hq4b | exact hq5a | exact hq5b
      | exact hq9a | exact hq9b | omega) only [mod33_diff_zero, mod33_diff_nowrap]
    repeat (first | rw [mod33_cntVal_eq] | rw [mod33_cntEq_eq])
    ring
  all_goals
    first
    | rw [show (2 : ZMod 33) = ((2 : ℕ) : ZMod 33) by simp, sum_list_corr hw]
    | rw [show (3 : ZMod 33) = ((3 : ℕ) : ZMod 33) by simp, sum_list_corr hw]
    | rw [show (4 : ZMod 33) = ((4 : ℕ) : ZMod 33) by simp, sum_list_corr hw]
    | rw [show (5 : ZMod 33) = ((5 : ℕ) : ZMod 33) by simp, sum_list_corr hw]
    | rw [show (6 : ZMod 33) = ((6 : ℕ) : ZMod 33) by simp, sum_list_corr hw]
    | rw [show (7 : ZMod 33) = ((7 : ℕ) : ZMod 33) by simp, sum_list_corr hw]
    | rw [show (8 : ZMod 33) = ((8 : ℕ) : ZMod 33) by simp, sum_list_corr hw]
    | rw [show (9 : ZMod 33) = ((9 : ℕ) : ZMod 33) by simp, sum_list_corr hw]
    dsimp only [xs33q]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    simp (discharger :=
      first
      | decide | exact Nat.zero_lt_three
      | exact hq1a | exact hq1b | exact hq3a | exact hq3b
      | exact hq4a | exact hq4b | exact hq5a | exact hq5b
      | exact hq9a | exact hq9b | omega) only [mod33_diff_zero, mod33_diff_nowrap, mod33_diff_wrap]
    try (repeat rw [mod33_next0 _ (by assumption)])
    repeat (first | rw [mod33_cntVal_eq] | rw [mod33_cntEq_eq] | rw [mod33_cntWrap_eq])
    ring

private lemma mod33_lift_eval {w : ZMod 33 → ℕ} (hw0 : w 0 = 1)
    (hwfib : ∀ r : ZMod 11,
      ∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦
        ZMod.castHom (show 11 ∣ 33 by decide) (ZMod 11) y = r), w y = v1Base r) :
    ∃ d1 d3 d4 d5 d9 : ℕ, d1 < 6 ∧ d3 < 6 ∧ d4 < 6 ∧ d5 < 6 ∧ d9 < 6 ∧
      (let q1a := optA d1; let q1b := optB d1
       let q3a := optA d3; let q3b := optB d3
       let q4a := optA d4; let q4b := optB d4
       let q5a := optA d5; let q5b := optB d5
       let q9a := optA d9; let q9b := optB d9
       let r1a := m3_1 q1a; let r1b := m3_1 q1b
       let r3a := m3_3 q3a; let r3b := m3_3 q3b
       let r4a := m3_4 q4a; let r4b := m3_4 q4b
       let r5a := m3_5 q5a; let r5b := m3_5 q5b
       let r9a := m3_9 q9a; let r9b := m3_9 q9b
       let u0 := 1 + cntVal r1a r1b 0 + cntVal r3a r3b 0 + cntVal r4a r4b 0 +
         cntVal r5a r5b 0 + cntVal r9a r9b 0
       let u1 := cntVal r1a r1b 1 + cntVal r3a r3b 1 + cntVal r4a r4b 1 +
         cntVal r5a r5b 1 + cntVal r9a r9b 1
       let u2 := 11 - u0 - u1
       let c0 := 11 + (if q1a == q1b then 2 else 0) + (if q3a == q3b then 2 else 0) +
         (if q4a == q4b then 2 else 0) + (if q5a == q5b then 2 else 0) +
         (if q9a == q9b then 2 else 0)
       (∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦
         ZMod.castHom (show 3 ∣ 33 by decide) (ZMod 3) y = 0), w y) = u0 ∧
       (∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦
         ZMod.castHom (show 3 ∣ 33 by decide) (ZMod 3) y = 1), w y) = u1 ∧
       u0 + u1 + u2 = 11 ∧
       (∑ y : ZMod 33, w y * w y) = c0 ∧
       (∑ y : ZMod 33, w (y + 1) * w y) =
         cntVal q1a q1b 0 + cntEq q4a q4b q3a q3b + cntEq q5a q5b q4a q4b ∧
       (∑ y : ZMod 33, w (y + 2) * w y) =
         cntVal q9a q9b 2 + cntEq q3a q3b q1a q1b + cntEq q5a q5b q3a q3b ∧
       (∑ y : ZMod 33, w (y + 3) * w y) =
         cntWrap q1a q1b q9a q9b + cntVal q3a q3b 0 + cntEq q4a q4b q1a q1b ∧
       (∑ y : ZMod 33, w (y + 4) * w y) =
         cntVal q4a q4b 0 + cntEq q5a q5b q1a q1b + cntEq q9a q9b q5a q5b ∧
       (∑ y : ZMod 33, w (y + 5) * w y) =
         cntWrap q3a q3b q9a q9b + cntVal q5a q5b 0 + cntEq q9a q9b q4a q4b ∧
       (∑ y : ZMod 33, w (y + 6) * w y) =
         cntVal q5a q5b 2 + cntWrap q4a q4b q9a q9b + cntEq q9a q9b q3a q3b ∧
       (∑ y : ZMod 33, w (y + 7) * w y) =
         cntVal q4a q4b 2 + cntWrap q1a q1b q5a q5b + cntWrap q5a q5b q9a q9b ∧
       (∑ y : ZMod 33, w (y + 8) * w y) =
         cntVal q3a q3b 2 + cntWrap q1a q1b q4a q4b + cntEq q9a q9b q1a q1b ∧
       (∑ y : ZMod 33, w (y + 9) * w y) =
         cntWrap q1a q1b q3a q3b + cntWrap q3a q3b q5a q5b + cntVal q9a q9b 0) := by
  have hfib_sum : ∀ idx : ℕ, idx < 11 →
      w (idx : ZMod 33) + w ((idx : ZMod 33) + 11) + w ((idx : ZMod 33) + 22) =
        v1Base (idx : ZMod 11) := by
    intro idx hidx
    have hs := hwfib (idx : ZMod 11)
    rw [fiber11_eq idx hidx] at hs
    have hd := fiber11_distinct idx hidx
    rw [Finset.sum_insert (by simp [hd.1, hd.2.1]),
      Finset.sum_insert (by simp [hd.2.2]), Finset.sum_singleton] at hs
    linarith
  have h0_fib := hfib_sum 0 (by decide)
  have hv_all := v1Base_val
  have h0_11 : w 11 = 0 ∧ w 22 = 0 := by
    have hv : v1Base 0 = 1 := hv_all.1
    simp only [Nat.cast_zero, zero_add] at h0_fib
    omega
  have hz_fib : ∀ idx : ℕ, idx < 11 → v1Base (idx : ZMod 11) = 0 →
      w (idx : ZMod 33) = 0 ∧ w ((idx : ZMod 33) + 11) = 0 ∧
        w ((idx : ZMod 33) + 22) = 0 := by
    intro idx hidx hv0
    have h := hfib_sum idx hidx
    rw [hv0] at h
    omega
  have hz2 := hz_fib 2 (by decide) hv_all.2.2.1
  have hz6 := hz_fib 6 (by decide) hv_all.2.2.2.2.2.2.1
  have hz7 := hz_fib 7 (by decide) hv_all.2.2.2.2.2.2.2.1
  have hz8 := hz_fib 8 (by decide) hv_all.2.2.2.2.2.2.2.2.1
  have hz10 := hz_fib 10 (by decide) hv_all.2.2.2.2.2.2.2.2.2.2
  simp only [Nat.cast_ofNat] at hz2 hz6 hz7 hz8 hz10
  obtain ⟨d1, hd1, hsp1⟩ :=
    split_two_nat (by
      have h := hfib_sum 1 (by decide)
      simp only [Nat.cast_one] at h; rw [hv_all.2.1] at h; exact h)
  obtain ⟨d3, hd3, hsp3⟩ :=
    split_two_nat (by
      have h := hfib_sum 3 (by decide)
      simp only [Nat.cast_ofNat] at h; rw [hv_all.2.2.2.1] at h; exact h)
  obtain ⟨d4, hd4, hsp4⟩ :=
    split_two_nat (by
      have h := hfib_sum 4 (by decide)
      simp only [Nat.cast_ofNat] at h; rw [hv_all.2.2.2.2.1] at h; exact h)
  obtain ⟨d5, hd5, hsp5⟩ :=
    split_two_nat (by
      have h := hfib_sum 5 (by decide)
      simp only [Nat.cast_ofNat] at h; rw [hv_all.2.2.2.2.2.1] at h; exact h)
  obtain ⟨d9, hd9, hsp9⟩ :=
    split_two_nat (by
      have h := hfib_sum 9 (by decide)
      simp only [Nat.cast_ofNat] at h; rw [hv_all.2.2.2.2.2.2.2.2.2.1] at h; exact h)
  refine ⟨d1, d3, d4, d5, d9, hd1, hd3, hd4, hd5, hd9, ?_⟩
  let q1a := optA d1; let q1b := optB d1
  let q3a := optA d3; let q3b := optB d3
  let q4a := optA d4; let q4b := optB d4
  let q5a := optA d5; let q5b := optB d5
  let q9a := optA d9; let q9b := optB d9
  let xs : List (ZMod 33) := xs33q q1a q1b q3a q3b q4a q4b q5a q5b q9a q9b
  have hw_pt : ∀ y : ZMod 33, w y = (xs.map fun x ↦ if y = x then 1 else 0).sum := by
    intro y
    rw [zmod33_fiber_decomp w y]
    have h11 : (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
    rw [h11, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 11).1 = 2 from rfl,
      show (3 : Fin 11).1 = 3 from rfl, show (4 : Fin 11).1 = 4 from rfl,
      show (5 : Fin 11).1 = 5 from rfl, show (6 : Fin 11).1 = 6 from rfl,
      show (7 : Fin 11).1 = 7 from rfl, show (8 : Fin 11).1 = 8 from rfl,
      show (9 : Fin 11).1 = 9 from rfl, show (10 : Fin 11).1 = 10 from rfl,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, hw0,
      h0_11.1, h0_11.2, hz2.1, hz2.2.1, hz2.2.2, hz6.1, hz6.2.1, hz6.2.2,
      hz7.1, hz7.2.1, hz7.2.2, hz8.1, hz8.2.1, hz8.2.2, hz10.1, hz10.2.1, hz10.2.2,
      ite_self, add_zero]
    rw [hsp1 y 1, hsp3 y 3, hsp4 y 4, hsp5 y 5, hsp9 y 9]
    dsimp only [xs, xs33q, q1a, q1b, q3a, q3b, q4a, q4b, q5a, q5b, q9a, q9b]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero]
    ring
  have hu_sum : ∀ a : ZMod 3,
      ∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦
        ZMod.castHom (show 3 ∣ 33 by decide) (ZMod 3) y = a), w y =
      (xs.map fun x ↦
        if ZMod.castHom (show 3 ∣ 33 by decide) (ZMod 3) x = a then 1 else 0).sum :=
    fun a ↦ sum_filter_list_eq hw_pt (ZMod.castHom (show 3 ∣ 33 by decide) (ZMod 3)) a
  have hm3_1 : ∀ q : ℕ, q < 3 → ZMod.castHom (show 3 ∣ 33 by decide) (ZMod 3)
      (((1 : ℕ) : ZMod 33) + 11 * (q : ZMod 33)) = (m3_1 q : ZMod 3) := by
    intro q hq; interval_cases q <;> decide
  have hm3_3 : ∀ q : ℕ, q < 3 → ZMod.castHom (show 3 ∣ 33 by decide) (ZMod 3)
      (((3 : ℕ) : ZMod 33) + 11 * (q : ZMod 33)) = (m3_3 q : ZMod 3) := by
    intro q hq; interval_cases q <;> decide
  have hm3_4 : ∀ q : ℕ, q < 3 → ZMod.castHom (show 3 ∣ 33 by decide) (ZMod 3)
      (((4 : ℕ) : ZMod 33) + 11 * (q : ZMod 33)) = (m3_4 q : ZMod 3) := by
    intro q hq; interval_cases q <;> decide
  have hm3_5 : ∀ q : ℕ, q < 3 → ZMod.castHom (show 3 ∣ 33 by decide) (ZMod 3)
      (((5 : ℕ) : ZMod 33) + 11 * (q : ZMod 33)) = (m3_5 q : ZMod 3) := by
    intro q hq; interval_cases q <;> decide
  have hm3_9 : ∀ q : ℕ, q < 3 → ZMod.castHom (show 3 ∣ 33 by decide) (ZMod 3)
      (((9 : ℕ) : ZMod 33) + 11 * (q : ZMod 33)) = (m3_9 q : ZMod 3) := by
    intro q hq; interval_cases q <;> decide
  have hq1a := optA_lt3 hd1; have hq1b := optB_lt3 hd1
  have hq3a := optA_lt3 hd3; have hq3b := optB_lt3 hd3
  have hq4a := optA_lt3 hd4; have hq4b := optB_lt3 hd4
  have hq5a := optA_lt3 hd5; have hq5b := optB_lt3 hd5
  have hq9a := optA_lt3 hd9; have hq9b := optB_lt3 hd9
  have hite_z3 : ∀ x a : ℕ, x < 3 → a < 3 →
      (if (x : ZMod 3) = (a : ZMod 3) then 1 else 0) = if x == a then 1 else 0 := by
    intro x a hx ha
    interval_cases x <;> interval_cases a <;> decide
  have hm3_lt : ∀ q : ℕ, q < 3 →
      m3_1 q < 3 ∧ m3_3 q < 3 ∧ m3_4 q < 3 ∧ m3_5 q < 3 ∧ m3_9 q < 3 := by
    intro q hq; interval_cases q <;> decide
  have hu0_eq :
      (∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦
        ZMod.castHom (show 3 ∣ 33 by decide) (ZMod 3) y = 0), w y) =
      1 + cntVal (m3_1 q1a) (m3_1 q1b) 0 + cntVal (m3_3 q3a) (m3_3 q3b) 0 +
        cntVal (m3_4 q4a) (m3_4 q4b) 0 + cntVal (m3_5 q5a) (m3_5 q5b) 0 +
        cntVal (m3_9 q9a) (m3_9 q9b) 0 := by
    rw [hu_sum 0]
    dsimp only [xs, xs33q]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.cast_zero, mul_zero,
      show ZMod.castHom (show 3 ∣ 33 by decide) (ZMod 3) 0 = 0 by decide, ↓reduceIte,
      hm3_1 q1a hq1a, hm3_1 q1b hq1b, hm3_3 q3a hq3a, hm3_3 q3b hq3b,
      hm3_4 q4a hq4a, hm3_4 q4b hq4b, hm3_5 q5a hq5a, hm3_5 q5b hq5b,
      hm3_9 q9a hq9a, hm3_9 q9b hq9b]
    rw [show (0 : ZMod 3) = ((0 : ℕ) : ZMod 3) by rfl,
      hite_z3 _ 0 (hm3_lt q1a hq1a).1 (by decide),
      hite_z3 _ 0 (hm3_lt q1b hq1b).1 (by decide),
      hite_z3 _ 0 (hm3_lt q3a hq3a).2.1 (by decide),
      hite_z3 _ 0 (hm3_lt q3b hq3b).2.1 (by decide),
      hite_z3 _ 0 (hm3_lt q4a hq4a).2.2.1 (by decide),
      hite_z3 _ 0 (hm3_lt q4b hq4b).2.2.1 (by decide),
      hite_z3 _ 0 (hm3_lt q5a hq5a).2.2.2.1 (by decide),
      hite_z3 _ 0 (hm3_lt q5b hq5b).2.2.2.1 (by decide),
      hite_z3 _ 0 (hm3_lt q9a hq9a).2.2.2.2 (by decide),
      hite_z3 _ 0 (hm3_lt q9b hq9b).2.2.2.2 (by decide)]
    simp only [cntVal]; ring
  have hu1_eq :
      (∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦
        ZMod.castHom (show 3 ∣ 33 by decide) (ZMod 3) y = 1), w y) =
      cntVal (m3_1 q1a) (m3_1 q1b) 1 + cntVal (m3_3 q3a) (m3_3 q3b) 1 +
        cntVal (m3_4 q4a) (m3_4 q4b) 1 + cntVal (m3_5 q5a) (m3_5 q5b) 1 +
        cntVal (m3_9 q9a) (m3_9 q9b) 1 := by
    rw [hu_sum 1]
    dsimp only [xs, xs33q]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.cast_zero, mul_zero, map_zero, show (0 : ZMod 3) ≠ 1 by decide, ↓reduceIte,
      zero_add,
      hm3_1 q1a hq1a, hm3_1 q1b hq1b, hm3_3 q3a hq3a, hm3_3 q3b hq3b,
      hm3_4 q4a hq4a, hm3_4 q4b hq4b, hm3_5 q5a hq5a, hm3_5 q5b hq5b,
      hm3_9 q9a hq9a, hm3_9 q9b hq9b]
    rw [show (1 : ZMod 3) = ((1 : ℕ) : ZMod 3) by rfl,
      hite_z3 _ 1 (hm3_lt q1a hq1a).1 (by decide),
      hite_z3 _ 1 (hm3_lt q1b hq1b).1 (by decide),
      hite_z3 _ 1 (hm3_lt q3a hq3a).2.1 (by decide),
      hite_z3 _ 1 (hm3_lt q3b hq3b).2.1 (by decide),
      hite_z3 _ 1 (hm3_lt q4a hq4a).2.2.1 (by decide),
      hite_z3 _ 1 (hm3_lt q4b hq4b).2.2.1 (by decide),
      hite_z3 _ 1 (hm3_lt q5a hq5a).2.2.2.1 (by decide),
      hite_z3 _ 1 (hm3_lt q5b hq5b).2.2.2.1 (by decide),
      hite_z3 _ 1 (hm3_lt q9a hq9a).2.2.2.2 (by decide),
      hite_z3 _ 1 (hm3_lt q9b hq9b).2.2.2.2 (by decide)]
    simp only [cntVal]; ring
  have hu01_le11 :
      1 + cntVal (m3_1 q1a) (m3_1 q1b) 0 + cntVal (m3_3 q3a) (m3_3 q3b) 0 +
        cntVal (m3_4 q4a) (m3_4 q4b) 0 + cntVal (m3_5 q5a) (m3_5 q5b) 0 +
        cntVal (m3_9 q9a) (m3_9 q9b) 0 +
      (cntVal (m3_1 q1a) (m3_1 q1b) 1 + cntVal (m3_3 q3a) (m3_3 q3b) 1 +
        cntVal (m3_4 q4a) (m3_4 q4b) 1 + cntVal (m3_5 q5a) (m3_5 q5b) 1 +
        cntVal (m3_9 q9a) (m3_9 q9b) 1) ≤ 11 := by
    have hcnt2 : ∀ a b : ℕ, cntVal a b 0 + cntVal a b 1 ≤ 2 := fun a b ↦ by
      simp only [cntVal, beq_iff_eq]
      split_ifs <;> omega
    have := hcnt2 (m3_1 q1a) (m3_1 q1b); have := hcnt2 (m3_3 q3a) (m3_3 q3b)
    have := hcnt2 (m3_4 q4a) (m3_4 q4b); have := hcnt2 (m3_5 q5a) (m3_5 q5b)
    have := hcnt2 (m3_9 q9a) (m3_9 q9b)
    omega
  have hu_add :
      (1 + cntVal (m3_1 q1a) (m3_1 q1b) 0 + cntVal (m3_3 q3a) (m3_3 q3b) 0 +
        cntVal (m3_4 q4a) (m3_4 q4b) 0 + cntVal (m3_5 q5a) (m3_5 q5b) 0 +
        cntVal (m3_9 q9a) (m3_9 q9b) 0) +
      (cntVal (m3_1 q1a) (m3_1 q1b) 1 + cntVal (m3_3 q3a) (m3_3 q3b) 1 +
        cntVal (m3_4 q4a) (m3_4 q4b) 1 + cntVal (m3_5 q5a) (m3_5 q5b) 1 +
        cntVal (m3_9 q9a) (m3_9 q9b) 1) +
      (11 - (1 + cntVal (m3_1 q1a) (m3_1 q1b) 0 + cntVal (m3_3 q3a) (m3_3 q3b) 0 +
        cntVal (m3_4 q4a) (m3_4 q4b) 0 + cntVal (m3_5 q5a) (m3_5 q5b) 0 +
        cntVal (m3_9 q9a) (m3_9 q9b) 0) -
        (cntVal (m3_1 q1a) (m3_1 q1b) 1 + cntVal (m3_3 q3a) (m3_3 q3b) 1 +
          cntVal (m3_4 q4a) (m3_4 q4b) 1 + cntVal (m3_5 q5a) (m3_5 q5b) 1 +
          cntVal (m3_9 q9a) (m3_9 q9b) 1)) = 11 := by omega
  have h0_eq : (∑ y : ZMod 33, w y * w y) =
      11 + (if q1a == q1b then 2 else 0) + (if q3a == q3b then 2 else 0) +
        (if q4a == q4b then 2 else 0) + (if q5a == q5b then 2 else 0) +
        (if q9a == q9b then 2 else 0) := by
    have h := sum_list_corr hw_pt 0
    simp only [add_zero] at h
    rw [h]
    dsimp only [xs, xs33q]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hpt_z : ∀ a b qa qb : ℕ, a < 11 → b < 11 → (a : ZMod 11) ≠ (b : ZMod 11) →
        (if (b : ZMod 33) + 11 * (qb : ZMod 33) = (a : ZMod 33) + 11 * (qa : ZMod 33)
          then 1 else 0) = 0 := by
      intro a b qa qb ha hb hne
      rw [ite_eq_right]; intro heq
      exact pair_diff_zero ha hb
        (show (a : ZMod 11) ≠ (b : ZMod 11) + ((0 : ℕ) : ZMod 11) from by simpa using hne)
        qa qb (by simpa using heq)
    have hpt_eq : ∀ a qa qb : ℕ, a < 11 → qa < 3 → qb < 3 →
        (if (a : ZMod 33) + 11 * (qb : ZMod 33) = (a : ZMod 33) + 11 * (qa : ZMod 33)
          then 1 else 0) = if qa == qb then 1 else 0 := by
      intro a qa qb ha hqa hqb
      have hrw := pair_diff_nowrap ha ha (by decide) (add_zero a).symm hqa hqb
      simp only [Nat.cast_zero, add_zero] at hrw
      by_cases h1 : (a : ZMod 33) + 11 * (qb : ZMod 33) = (a : ZMod 33) + 11 * (qa : ZMod 33)
      · have h2 : qa = qb := hrw.mp h1
        simp [h1, h2]
      · have h2 : qa ≠ qb := fun h0 ↦ h1 (hrw.mpr h0)
        simp [h1, h2]
    have hpt0 : ((0 : ℕ) : ZMod 33) + 11 * ((0 : ℕ) : ZMod 33) = 0 := by simp
    have hz_all : ∀ a b qa qb : ℕ, a < 11 → b < 11 → a ≠ b →
        (if (b : ZMod 33) + 11 * (qb : ZMod 33) = (a : ZMod 33) + 11 * (qa : ZMod 33)
          then 1 else 0) = 0 := by
      intro a b qa qb ha hb hab
      refine hpt_z a b qa qb ha hb ?_
      rw [ne_eq, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      exact hab
    have hz_0 : ∀ a qa : ℕ, a < 11 → a ≠ 0 →
        (if (0 : ZMod 33) = (a : ZMod 33) + 11 * (qa : ZMod 33) then 1 else 0) = 0 ∧
        (if (a : ZMod 33) + 11 * (qa : ZMod 33) = (0 : ZMod 33) then 1 else 0) = 0 := by
      intro a qa ha hne
      refine ⟨?_, ?_⟩
      · simpa using hz_all a 0 qa 0 ha (by decide) hne
      · simpa using hz_all 0 a 0 qa (by decide) ha hne.symm
    simp only [hpt0, hz_0 1 q1a (by decide) (by decide), hz_0 1 q1b (by decide) (by decide),
      hz_0 3 q3a (by decide) (by decide), hz_0 3 q3b (by decide) (by decide),
      hz_0 4 q4a (by decide) (by decide), hz_0 4 q4b (by decide) (by decide),
      hz_0 5 q5a (by decide) (by decide), hz_0 5 q5b (by decide) (by decide),
      hz_0 9 q9a (by decide) (by decide), hz_0 9 q9b (by decide) (by decide),
      hpt_eq 1 q1a q1b (by decide) hq1a hq1b, hpt_eq 1 q1b q1a (by decide) hq1b hq1a,
      hpt_eq 3 q3a q3b (by decide) hq3a hq3b, hpt_eq 3 q3b q3a (by decide) hq3b hq3a,
      hpt_eq 4 q4a q4b (by decide) hq4a hq4b, hpt_eq 4 q4b q4a (by decide) hq4b hq4a,
      hpt_eq 5 q5a q5b (by decide) hq5a hq5b, hpt_eq 5 q5b q5a (by decide) hq5b hq5a,
      hpt_eq 9 q9a q9b (by decide) hq9a hq9b, hpt_eq 9 q9b q9a (by decide) hq9b hq9a,
      hz_all 1 3 _ _ (by decide) (by decide) (by decide),
      hz_all 1 4 _ _ (by decide) (by decide) (by decide),
      hz_all 1 5 _ _ (by decide) (by decide) (by decide),
      hz_all 1 9 _ _ (by decide) (by decide) (by decide),
      hz_all 3 1 _ _ (by decide) (by decide) (by decide),
      hz_all 3 4 _ _ (by decide) (by decide) (by decide),
      hz_all 3 5 _ _ (by decide) (by decide) (by decide),
      hz_all 3 9 _ _ (by decide) (by decide) (by decide),
      hz_all 4 1 _ _ (by decide) (by decide) (by decide),
      hz_all 4 3 _ _ (by decide) (by decide) (by decide),
      hz_all 4 5 _ _ (by decide) (by decide) (by decide),
      hz_all 4 9 _ _ (by decide) (by decide) (by decide),
      hz_all 5 1 _ _ (by decide) (by decide) (by decide),
      hz_all 5 3 _ _ (by decide) (by decide) (by decide),
      hz_all 5 4 _ _ (by decide) (by decide) (by decide),
      hz_all 5 9 _ _ (by decide) (by decide) (by decide),
      hz_all 9 1 _ _ (by decide) (by decide) (by decide),
      hz_all 9 3 _ _ (by decide) (by decide) (by decide),
      hz_all 9 4 _ _ (by decide) (by decide) (by decide),
      hz_all 9 5 _ _ (by decide) (by decide) (by decide),
      ↓reduceIte]
    have hbeq : ∀ a b : ℕ, (a == b) = (b == a) := fun a b ↦ by
      by_cases h : a = b
      · simp [h]
      · simp [h, Ne.symm h]
    have hmul2 : ∀ a b : ℕ,
        (if (a == b) = true then 1 else 0) * 2 = if (a == b) = true then 2 else 0 :=
      fun a b ↦ by by_cases h : a = b <;> simp [h]
    rw [hbeq q1b q1a, hbeq q3b q3a, hbeq q4b q4a, hbeq q5b q5a, hbeq q9b q9a]
    ring_nf
    rw [hmul2 q1a q1b, hmul2 q3a q3b, hmul2 q4a q4b, hmul2 q5a q5b, hmul2 q9a q9b]
  have hc19 := mod33_xs_c19 hq1a hq1b hq3a hq3b hq4a hq4b hq5a hq5b hq9a hq9b hw_pt
  exact ⟨hu0_eq, hu1_eq, hu_add, h0_eq, hc19.1, hc19.2.1, hc19.2.2.1,
    hc19.2.2.2.1, hc19.2.2.2.2.1, hc19.2.2.2.2.2.1, hc19.2.2.2.2.2.2.1,
    hc19.2.2.2.2.2.2.2.1, hc19.2.2.2.2.2.2.2.2⟩

private lemma c0_cases (b1 b3 b4 b5 b9 : Bool) :
    let s := 11 + (if b1 then 2 else 0) + (if b3 then 2 else 0) +
      (if b4 then 2 else 0) + (if b5 then 2 else 0) + (if b9 then 2 else 0)
    s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17 ∨ s = 19 ∨ s = 21 := by
  cases b1 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b9 <;> simp

private lemma mod33_memA {d1 d3 d4 d5 d9 : ℕ}
    (h1 : d1 < 6) (h3 : d3 < 6) (h4 : d4 < 6) (h5 : d5 < 6) (h9 : d9 < 6) :
    let q1a := optA d1; let q1b := optB d1
    let q3a := optA d3; let q3b := optB d3
    let q4a := optA d4; let q4b := optB d4
    let q5a := optA d5; let q5b := optB d5
    let q9a := optA d9; let q9b := optB d9
    let c0 := 11 + (if q1a == q1b then 2 else 0) + (if q3a == q3b then 2 else 0) +
      (if q4a == q4b then 2 else 0) + (if q5a == q5b then 2 else 0) +
      (if q9a == q9b then 2 else 0)
    let r1a := m3_1 q1a; let r1b := m3_1 q1b
    let r3a := m3_3 q3a; let r3b := m3_3 q3b
    let r4a := m3_4 q4a; let r4b := m3_4 q4b
    let r5a := m3_5 q5a; let r5b := m3_5 q5b
    let r9a := m3_9 q9a; let r9b := m3_9 q9b
    let u0 := 1 + cntVal r1a r1b 0 + cntVal r3a r3b 0 + cntVal r4a r4b 0 +
      cntVal r5a r5b 0 + cntVal r9a r9b 0
    let u1 := cntVal r1a r1b 1 + cntVal r3a r3b 1 + cntVal r4a r4b 1 +
      cntVal r5a r5b 1 + cntVal r9a r9b 1
    let u2 := 11 - u0 - u1
    let usq := u0 * u0 + u1 * u1 + u2 * u2
    let c1 := cntVal q1a q1b 0 + cntEq q4a q4b q3a q3b + cntEq q5a q5b q4a q4b
    let c2 := cntVal q9a q9b 2 + cntEq q3a q3b q1a q1b + cntEq q5a q5b q3a q3b
    let c3 := cntWrap q1a q1b q9a q9b + cntVal q3a q3b 0 + cntEq q4a q4b q1a q1b
    let c4 := cntVal q4a q4b 0 + cntEq q5a q5b q1a q1b + cntEq q9a q9b q5a q5b
    let c5 := cntWrap q3a q3b q9a q9b + cntVal q5a q5b 0 + cntEq q9a q9b q4a q4b
    let c6 := cntVal q5a q5b 2 + cntWrap q4a q4b q9a q9b + cntEq q9a q9b q3a q3b
    let c7 := cntVal q4a q4b 2 + cntWrap q1a q1b q5a q5b + cntWrap q5a q5b q9a q9b
    let c8 := cntVal q3a q3b 2 + cntWrap q1a q1b q4a q4b + cntEq q9a q9b q1a q1b
    let c9 := cntWrap q1a q1b q3a q3b + cntWrap q3a q3b q5a q5b + cntVal q9a q9b 0
    (c0 = 11 ∨ c0 = 13) → (usq = 43 ∨ usq = 45) →
    c1 ≤ 7 → c2 ≤ 7 → c3 ≤ 6 → c4 ≤ 7 → c5 ≤ 7 → c6 ≤ 6 → c7 ≤ 7 → c8 ≤ 7 → c9 ≤ 6 →
    tree33.mem (c0 + 32 * (c1 + 8 * (c2 + 8 * (c3 + 8 * (c4 +
      8 * (c5 + 8 * (c6 + 8 * (c7 + 8 * (c8 + 8 * c9))))))))) = true := by
  intro q1a q1b q3a q3b q4a q4b q5a q5b q9a q9b c0
    r1a r1b r3a r3b r4a r4b r5a r5b r9a r9b u0 u1 u2 usq c1 c2 c3 c4 c5 c6 c7 c8 c9
    hc0 hus h1' h2' h3' h4' h5' h6' h7' h8' h9'
  exact check33Body_true hc0 hus h1' h2' h3' h4' h5' h6' h7' h8' h9'
    (check33A_all h1 h3 h4 h5 h9)

private lemma mod33_memB {d1 d3 d4 d5 d9 : ℕ}
    (h1 : d1 < 6) (h3 : d3 < 6) (h4 : d4 < 6) (h5 : d5 < 6) (h9 : d9 < 6) :
    let q1a := optA d1; let q1b := optB d1
    let q3a := optA d3; let q3b := optB d3
    let q4a := optA d4; let q4b := optB d4
    let q5a := optA d5; let q5b := optB d5
    let q9a := optA d9; let q9b := optB d9
    let c0 := 11 + (if q1a == q1b then 2 else 0) + (if q3a == q3b then 2 else 0) +
      (if q4a == q4b then 2 else 0) + (if q5a == q5b then 2 else 0) +
      (if q9a == q9b then 2 else 0)
    let r1a := m3_1 q1a; let r1b := m3_1 q1b
    let r3a := m3_3 q3a; let r3b := m3_3 q3b
    let r4a := m3_4 q4a; let r4b := m3_4 q4b
    let r5a := m3_5 q5a; let r5b := m3_5 q5b
    let r9a := m3_9 q9a; let r9b := m3_9 q9b
    let u0 := 1 + cntVal r1a r1b 0 + cntVal r3a r3b 0 + cntVal r4a r4b 0 +
      cntVal r5a r5b 0 + cntVal r9a r9b 0
    let u1 := cntVal r1a r1b 1 + cntVal r3a r3b 1 + cntVal r4a r4b 1 +
      cntVal r5a r5b 1 + cntVal r9a r9b 1
    let u2 := 11 - u0 - u1
    let usq := u0 * u0 + u1 * u1 + u2 * u2
    let c1 := cntVal q1a q1b 0 + cntEq q4a q4b q3a q3b + cntEq q5a q5b q4a q4b
    let c2 := cntVal q9a q9b 2 + cntEq q3a q3b q1a q1b + cntEq q5a q5b q3a q3b
    let c3 := cntWrap q1a q1b q9a q9b + cntVal q3a q3b 0 + cntEq q4a q4b q1a q1b
    let c4 := cntVal q4a q4b 0 + cntEq q5a q5b q1a q1b + cntEq q9a q9b q5a q5b
    let c5 := cntWrap q3a q3b q9a q9b + cntVal q5a q5b 0 + cntEq q9a q9b q4a q4b
    let c6 := cntVal q5a q5b 2 + cntWrap q4a q4b q9a q9b + cntEq q9a q9b q3a q3b
    let c7 := cntVal q4a q4b 2 + cntWrap q1a q1b q5a q5b + cntWrap q5a q5b q9a q9b
    let c8 := cntVal q3a q3b 2 + cntWrap q1a q1b q4a q4b + cntEq q9a q9b q1a q1b
    let c9 := cntWrap q1a q1b q3a q3b + cntWrap q3a q3b q5a q5b + cntVal q9a q9b 0
    (c0 = 15 ∨ c0 = 17) → (usq = 43 ∨ usq = 45) →
    c1 ≤ 7 → c2 ≤ 7 → c3 ≤ 6 → c4 ≤ 7 → c5 ≤ 7 → c6 ≤ 6 → c7 ≤ 7 → c8 ≤ 7 → c9 ≤ 6 →
    tree33.mem ((28 - c0) + 32 * ((7 - c1) + 8 * ((7 - c2) + 8 * ((6 - c3) +
      8 * ((7 - c4) + 8 * ((7 - c5) + 8 * ((6 - c6) + 8 * ((7 - c7) +
      8 * ((7 - c8) + 8 * (6 - c9)))))))))) = false := by
  intro q1a q1b q3a q3b q4a q4b q5a q5b q9a q9b c0
    r1a r1b r3a r3b r4a r4b r5a r5b r9a r9b u0 u1 u2 usq c1 c2 c3 c4 c5 c6 c7 c8 c9
    hc0 hus h1' h2' h3' h4' h5' h6' h7' h8' h9'
  exact check33Body_false hc0 hus h1' h2' h3' h4' h5' h6' h7' h8' h9'
    (check33B_all h1 h3 h4 h5 h9)

/-- No aligned pair `(w 0, w 1)` of `11`-element multisets over `ZMod 33` lifting `v1Base` with
`w i 0 = 1` and `ZMod 3` fiber sum-of-squares in `{43, 45}` satisfies the cyclic `(231, 11, 11, 1)`
relative difference family autocorrelation identities modulo `33`. -/
theorem mod33_aligned_pair_false (w : Fin 2 → ZMod 33 → ℕ)
    (hw0 : ∀ i : Fin 2, w i 0 = 1)
    (hwfib : ∀ i : Fin 2, ∀ r : ZMod 11,
      ∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦
        ZMod.castHom (show 11 ∣ 33 by decide) (ZMod 11) y = r), w i y = v1Base r)
    (hcorr_w : ∀ s : ZMod 33,
      ∑ i : Fin 2, ∑ y : ZMod 33, w i (y + s) * w i y =
        (if 3 ∣ s.val then 6 else 7) + if s = 0 then 22 else 0)
    (hu3_sum11 : ∀ i : Fin 2,
      let π₃ := ZMod.castHom (show 3 ∣ 33 by decide) (ZMod 3)
      let u3 : ZMod 3 → ℕ :=
        fun a ↦ ∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦ π₃ y = a), w i y
      u3 0 + u3 1 + u3 2 = 11)
    (husq :
      let π₃ := ZMod.castHom (show 3 ∣ 33 by decide) (ZMod 3)
      let u3 : Fin 2 → ZMod 3 → ℕ :=
        fun i a ↦ ∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦ π₃ y = a), w i y
      (u3 0 0 * u3 0 0 + u3 0 1 * u3 0 1 + u3 0 2 * u3 0 2 = 43 ∨
        u3 0 0 * u3 0 0 + u3 0 1 * u3 0 1 + u3 0 2 * u3 0 2 = 45) ∧
      (u3 1 0 * u3 1 0 + u3 1 1 * u3 1 1 + u3 1 2 * u3 1 2 = 43 ∨
        u3 1 0 * u3 1 0 + u3 1 1 * u3 1 1 + u3 1 2 * u3 1 2 = 45)) :
    False := by
  let π₃ := ZMod.castHom (show 3 ∣ 33 by decide) (ZMod 3)
  let u3 : Fin 2 → ZMod 3 → ℕ :=
    fun i a ↦ ∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦ π₃ y = a), w i y
  have hu2_0 : u3 0 2 = 11 - u3 0 0 - u3 0 1 := by
    have h := hu3_sum11 0; dsimp only [π₃, u3] at h ⊢; omega
  have hu2_1 : u3 1 2 = 11 - u3 1 0 - u3 1 1 := by
    have h := hu3_sum11 1; dsimp only [π₃, u3] at h ⊢; omega
  have hus0 :
      u3 0 0 * u3 0 0 + u3 0 1 * u3 0 1 +
        (11 - u3 0 0 - u3 0 1) * (11 - u3 0 0 - u3 0 1) = 43 ∨
      u3 0 0 * u3 0 0 + u3 0 1 * u3 0 1 +
        (11 - u3 0 0 - u3 0 1) * (11 - u3 0 0 - u3 0 1) = 45 := by
    have h := husq.1; dsimp only [u3, π₃] at hu2_0 h ⊢; rw [← hu2_0]; exact h
  have hus1 :
      u3 1 0 * u3 1 0 + u3 1 1 * u3 1 1 +
        (11 - u3 1 0 - u3 1 1) * (11 - u3 1 0 - u3 1 1) = 43 ∨
      u3 1 0 * u3 1 0 + u3 1 1 * u3 1 1 +
        (11 - u3 1 0 - u3 1 1) * (11 - u3 1 0 - u3 1 1) = 45 := by
    have h := husq.2; dsimp only [u3, π₃] at hu2_1 h ⊢; rw [← hu2_1]; exact h
  have hsum2 : ∀ g : Fin 2 → ℕ, ∑ i : Fin 2, g i = g 0 + g 1 := fun g ↦ by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have fin2_cases : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> [left; right] <;> rfl
  have hbd_w : ∀ i : Fin 2, ∀ s : ZMod 33, s ≠ 0 →
      (∑ y : ZMod 33, w i (y + s) * w i y) ≤ if 3 ∣ s.val then 6 else 7 := by
    intro i s hs
    have h := hcorr_w s
    rw [hsum2, ite_eq_right hs, add_zero] at h
    rcases fin2_cases i with rfl | rfl <;> omega
  have hc0_sum : (∑ y : ZMod 33, w 0 y * w 0 y) + (∑ y : ZMod 33, w 1 y * w 1 y) = 28 := by
    have h0 := hcorr_w 0
    simp only [hsum2, add_zero, ZMod.val_zero, dvd_zero, ↓reduceIte] at h0
    exact h0
  have hlift := fun i : Fin 2 ↦ mod33_lift_eval (hw0 i) (hwfib i)
  rcases hlift 0 with ⟨d1_0, d3_0, d4_0, d5_0, d9_0, hd1_0, hd3_0, hd4_0, hd5_0, hd9_0, hl0⟩
  rcases hlift 1 with ⟨d1_1, d3_1, d4_1, d5_1, d9_1, hd1_1, hd3_1, hd4_1, hd5_1, hd9_1, hl1⟩
  rcases hl0 with ⟨h0_u0, h0_u1, _, h0_c0, h0_c1, h0_c2, h0_c3, h0_c4, h0_c5, h0_c6, h0_c7, h0_c8,
    h0_c9⟩
  rcases hl1 with ⟨h1_u0, h1_u1, _, h1_c0, h1_c1, h1_c2, h1_c3, h1_c4, h1_c5, h1_c6, h1_c7, h1_c8,
    h1_c9⟩
  have hc0_pos : ∀ i : Fin 2,
      (∑ y : ZMod 33, w i y * w i y) = 11 ∨ (∑ y : ZMod 33, w i y * w i y) = 13 ∨
      (∑ y : ZMod 33, w i y * w i y) = 15 ∨ (∑ y : ZMod 33, w i y * w i y) = 17 ∨
      (∑ y : ZMod 33, w i y * w i y) = 19 ∨ (∑ y : ZMod 33, w i y * w i y) = 21 := by
    intro i
    rcases fin2_cases i with rfl | rfl
    · rw [h0_c0]; exact c0_cases _ _ _ _ _
    · rw [h1_c0]; exact c0_cases _ _ _ _ _
  have hle_c0 : ∃ i₀ i₁ : Fin 2, i₀ ≠ i₁ ∧
      ((∑ y : ZMod 33, w i₀ y * w i₀ y) = 11 ∨ (∑ y : ZMod 33, w i₀ y * w i₀ y) = 13) ∧
      ((∑ y : ZMod 33, w i₁ y * w i₁ y) = 15 ∨ (∑ y : ZMod 33, w i₁ y * w i₁ y) = 17) := by
    rcases hc0_pos 0 with h0 | h0 | h0 | h0 | h0 | h0 <;>
      rcases hc0_pos 1 with h1 | h1 | h1 | h1 | h1 | h1 <;> (try omega)
    · exact ⟨0, 1, by decide, Or.inl h0, Or.inr h1⟩
    · exact ⟨0, 1, by decide, Or.inr h0, Or.inl h1⟩
    · exact ⟨1, 0, by decide, Or.inr h1, Or.inl h0⟩
    · exact ⟨1, 0, by decide, Or.inl h1, Or.inr h0⟩
  rcases hle_c0 with ⟨i₀, i₁, hne_i, hc0_A, hc0_B⟩
  have hbd_val : ∀ i : Fin 2,
      (∑ y : ZMod 33, w i (y + 1) * w i y) ≤ 7 ∧
      (∑ y : ZMod 33, w i (y + 2) * w i y) ≤ 7 ∧
      (∑ y : ZMod 33, w i (y + 3) * w i y) ≤ 6 ∧
      (∑ y : ZMod 33, w i (y + 4) * w i y) ≤ 7 ∧
      (∑ y : ZMod 33, w i (y + 5) * w i y) ≤ 7 ∧
      (∑ y : ZMod 33, w i (y + 6) * w i y) ≤ 6 ∧
      (∑ y : ZMod 33, w i (y + 7) * w i y) ≤ 7 ∧
      (∑ y : ZMod 33, w i (y + 8) * w i y) ≤ 7 ∧
      (∑ y : ZMod 33, w i (y + 9) * w i y) ≤ 6 :=
    fun i ↦
      ⟨hbd_w i 1 (by decide), hbd_w i 2 (by decide), hbd_w i 3 (by decide),
       hbd_w i 4 (by decide), hbd_w i 5 (by decide), hbd_w i 6 (by decide),
       hbd_w i 7 (by decide), hbd_w i 8 (by decide), hbd_w i 9 (by decide)⟩
  have hcontra_pair : ∀ (j₀ j₁ : Fin 2), j₀ ≠ j₁ →
      ((∑ y : ZMod 33, w j₀ y * w j₀ y) = 11 ∨ (∑ y : ZMod 33, w j₀ y * w j₀ y) = 13) →
      ((∑ y : ZMod 33, w j₁ y * w j₁ y) = 15 ∨ (∑ y : ZMod 33, w j₁ y * w j₁ y) = 17) →
      False := by
    intro j₀ j₁ hj_ne hj0 hj1
    have hkey_eq :
        (∑ y : ZMod 33, w j₀ y * w j₀ y) +
        32 * ((∑ y : ZMod 33, w j₀ (y + 1) * w j₀ y) +
          8 * ((∑ y : ZMod 33, w j₀ (y + 2) * w j₀ y) +
            8 * ((∑ y : ZMod 33, w j₀ (y + 3) * w j₀ y) +
              8 * ((∑ y : ZMod 33, w j₀ (y + 4) * w j₀ y) +
                8 * ((∑ y : ZMod 33, w j₀ (y + 5) * w j₀ y) +
                  8 * ((∑ y : ZMod 33, w j₀ (y + 6) * w j₀ y) +
                    8 * ((∑ y : ZMod 33, w j₀ (y + 7) * w j₀ y) +
                      8 * ((∑ y : ZMod 33, w j₀ (y + 8) * w j₀ y) +
                        8 * (∑ y : ZMod 33, w j₀ (y + 9) * w j₀ y))))))))) =
        (28 - (∑ y : ZMod 33, w j₁ y * w j₁ y)) +
        32 * ((7 - (∑ y : ZMod 33, w j₁ (y + 1) * w j₁ y)) +
          8 * ((7 - (∑ y : ZMod 33, w j₁ (y + 2) * w j₁ y)) +
            8 * ((6 - (∑ y : ZMod 33, w j₁ (y + 3) * w j₁ y)) +
              8 * ((7 - (∑ y : ZMod 33, w j₁ (y + 4) * w j₁ y)) +
                8 * ((7 - (∑ y : ZMod 33, w j₁ (y + 5) * w j₁ y)) +
                  8 * ((6 - (∑ y : ZMod 33, w j₁ (y + 6) * w j₁ y)) +
                    8 * ((7 - (∑ y : ZMod 33, w j₁ (y + 7) * w j₁ y)) +
                      8 * ((7 - (∑ y : ZMod 33, w j₁ (y + 8) * w j₁ y)) +
                        8 * (6 - (∑ y : ZMod 33, w j₁ (y + 9) * w j₁ y)))))))))) := by
      have hp0 : (∑ y : ZMod 33, w j₀ y * w j₀ y) = 28 - (∑ y : ZMod 33, w j₁ y * w j₁ y) := by
        rcases fin2_cases j₀ with rfl | rfl <;> rcases fin2_cases j₁ with rfl | rfl <;>
          first | exact absurd rfl hj_ne | omega
      have hps : ∀ s : ZMod 33, s ≠ 0 →
          (∑ y : ZMod 33, w j₀ (y + s) * w j₀ y) =
            (if 3 ∣ s.val then 6 else 7) - (∑ y : ZMod 33, w j₁ (y + s) * w j₁ y) := by
        intro s hs
        have h := hcorr_w s
        rw [hsum2, ite_eq_right hs, add_zero] at h
        rcases fin2_cases j₀ with rfl | rfl <;> rcases fin2_cases j₁ with rfl | rfl <;>
          first | exact absurd rfl hj_ne | omega
      rw [hp0,
        hps 1 (by decide), show (if 3 ∣ (1 : ZMod 33).val then 6 else 7) = 7 by decide,
        hps 2 (by decide), show (if 3 ∣ (2 : ZMod 33).val then 6 else 7) = 7 by decide,
        hps 3 (by decide), show (if 3 ∣ (3 : ZMod 33).val then 6 else 7) = 6 by decide,
        hps 4 (by decide), show (if 3 ∣ (4 : ZMod 33).val then 6 else 7) = 7 by decide,
        hps 5 (by decide), show (if 3 ∣ (5 : ZMod 33).val then 6 else 7) = 7 by decide,
        hps 6 (by decide), show (if 3 ∣ (6 : ZMod 33).val then 6 else 7) = 6 by decide,
        hps 7 (by decide), show (if 3 ∣ (7 : ZMod 33).val then 6 else 7) = 7 by decide,
        hps 8 (by decide), show (if 3 ∣ (8 : ZMod 33).val then 6 else 7) = 7 by decide,
        hps 9 (by decide), show (if 3 ∣ (9 : ZMod 33).val then 6 else 7) = 6 by decide]
    have hb0 := hbd_val 0
    have hb1 := hbd_val 1
    rcases fin2_cases j₀ with rfl | rfl <;> rcases fin2_cases j₁ with rfl | rfl
    · exact absurd rfl hj_ne
    · have hA := mod33_memA hd1_0 hd3_0 hd4_0 hd5_0 hd9_0
        (by rw [← h0_c0]; exact hj0)
        (by dsimp only [u3, π₃] at hus0; rw [← h0_u0, ← h0_u1]; exact hus0)
        (by rw [← h0_c1]; exact hb0.1) (by rw [← h0_c2]; exact hb0.2.1)
        (by rw [← h0_c3]; exact hb0.2.2.1) (by rw [← h0_c4]; exact hb0.2.2.2.1)
        (by rw [← h0_c5]; exact hb0.2.2.2.2.1) (by rw [← h0_c6]; exact hb0.2.2.2.2.2.1)
        (by rw [← h0_c7]; exact hb0.2.2.2.2.2.2.1) (by rw [← h0_c8]; exact hb0.2.2.2.2.2.2.2.1)
        (by rw [← h0_c9]; exact hb0.2.2.2.2.2.2.2.2)
      have hB := mod33_memB hd1_1 hd3_1 hd4_1 hd5_1 hd9_1
        (by rw [← h1_c0]; exact hj1)
        (by dsimp only [u3, π₃] at hus1; rw [← h1_u0, ← h1_u1]; exact hus1)
        (by rw [← h1_c1]; exact hb1.1) (by rw [← h1_c2]; exact hb1.2.1)
        (by rw [← h1_c3]; exact hb1.2.2.1) (by rw [← h1_c4]; exact hb1.2.2.2.1)
        (by rw [← h1_c5]; exact hb1.2.2.2.2.1) (by rw [← h1_c6]; exact hb1.2.2.2.2.2.1)
        (by rw [← h1_c7]; exact hb1.2.2.2.2.2.2.1) (by rw [← h1_c8]; exact hb1.2.2.2.2.2.2.2.1)
        (by rw [← h1_c9]; exact hb1.2.2.2.2.2.2.2.2)
      rw [← h0_c0, ← h0_c1, ← h0_c2, ← h0_c3, ← h0_c4, ← h0_c5, ← h0_c6, ← h0_c7, ← h0_c8,
        ← h0_c9] at hA
      rw [← h1_c0, ← h1_c1, ← h1_c2, ← h1_c3, ← h1_c4, ← h1_c5, ← h1_c6, ← h1_c7, ← h1_c8,
        ← h1_c9] at hB
      rw [hkey_eq, hB] at hA
      cases hA
    · have hA := mod33_memA hd1_1 hd3_1 hd4_1 hd5_1 hd9_1
        (by rw [← h1_c0]; exact hj0)
        (by dsimp only [u3, π₃] at hus1; rw [← h1_u0, ← h1_u1]; exact hus1)
        (by rw [← h1_c1]; exact hb1.1) (by rw [← h1_c2]; exact hb1.2.1)
        (by rw [← h1_c3]; exact hb1.2.2.1) (by rw [← h1_c4]; exact hb1.2.2.2.1)
        (by rw [← h1_c5]; exact hb1.2.2.2.2.1) (by rw [← h1_c6]; exact hb1.2.2.2.2.2.1)
        (by rw [← h1_c7]; exact hb1.2.2.2.2.2.2.1) (by rw [← h1_c8]; exact hb1.2.2.2.2.2.2.2.1)
        (by rw [← h1_c9]; exact hb1.2.2.2.2.2.2.2.2)
      have hB := mod33_memB hd1_0 hd3_0 hd4_0 hd5_0 hd9_0
        (by rw [← h0_c0]; exact hj1)
        (by dsimp only [u3, π₃] at hus0; rw [← h0_u0, ← h0_u1]; exact hus0)
        (by rw [← h0_c1]; exact hb0.1) (by rw [← h0_c2]; exact hb0.2.1)
        (by rw [← h0_c3]; exact hb0.2.2.1) (by rw [← h0_c4]; exact hb0.2.2.2.1)
        (by rw [← h0_c5]; exact hb0.2.2.2.2.1) (by rw [← h0_c6]; exact hb0.2.2.2.2.2.1)
        (by rw [← h0_c7]; exact hb0.2.2.2.2.2.2.1) (by rw [← h0_c8]; exact hb0.2.2.2.2.2.2.2.1)
        (by rw [← h0_c9]; exact hb0.2.2.2.2.2.2.2.2)
      rw [← h1_c0, ← h1_c1, ← h1_c2, ← h1_c3, ← h1_c4, ← h1_c5, ← h1_c6, ← h1_c7, ← h1_c8,
        ← h1_c9] at hA
      rw [← h0_c0, ← h0_c1, ← h0_c2, ← h0_c3, ← h0_c4, ← h0_c5, ← h0_c6, ← h0_c7, ← h0_c8,
        ← h0_c9] at hB
      rw [hkey_eq, hB] at hA
      cases hA
    · exact absurd rfl hj_ne
  exact hcontra_pair i₀ i₁ hne_i hc0_A hc0_B

end ShortOrbit231Mod33

end Papers.arxiv_2401_08274
