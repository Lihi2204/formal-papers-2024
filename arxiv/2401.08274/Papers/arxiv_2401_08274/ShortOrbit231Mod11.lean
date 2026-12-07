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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modulo-11 Classification for `(231, 11, 11, 1)` Short-Orbit Relative Difference Families

Internal helper module proving `mod11_classification`: any pair of `11`-element multisets over
`ZMod 11` whose autocorrelation sums to `20 + 22 * δ_{s, 0}` must both be translates of
`v1Base = 2 · χ_QR + 1 · {0}` or its negation `v2Neg`.

## Main declarations

- `cs11`, `v1Base`, `v2Neg`, `mod11_classification`.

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

section ShortOrbit231Mod11
open NatTree

private def tree15 : NatTree :=
  (B 2236093 (B 2032813 (B 1847613 (B 1838793 (B 1653553 N N) N) (B 1866533 (B 1857273 N N) N))
  (B 2042933 (B 2042073 (B 2033253 N N) N) (B 2051313 N N))) (B 2246653 (B 2236973 (B 2236553 (B
  2236113 N N) N) (B 2245773 N N)) (B 2431013 (B 2430573 (B 2255033 N N) N) (B 2439813 N N))))

private def tree17 : NatTree :=
  (B 2060172 (B 1848012 (B 1653532 (B 1634172 (B 1459072 (B 1440572 (B 1440152 (B 1245672 N N)
  N) (B 1458652 (B 1449832 N N) N)) (B 1477992 (B 1468332 (B 1468312 N N) N) (B 1626232 (B
  1487232 N N) N))) (B 1644312 (B 1643452 (B 1635072 (B 1634612 N N) N) (B 1643872 (B 1643852 N
  N) N)) (B 1652732 (B 1652712 (B 1644732 N N) N) (B 1653152 N N)))) (B 1820712 (B 1672472 (B
  1662812 (B 1662792 (B 1662392 N N) N) (B 1672032 (B 1663232 N N) N)) (B 1690952 (B 1681312 (B
  1672892 N N) N) (B 1691392 (B 1690972 N N) N))) (B 1838772 (B 1837892 (B 1829952 (B 1829532 N
  N) N) (B 1838352 (B 1838332 N N) N)) (B 1847572 (B 1847152 (B 1838792 N N) N) (B 1847612 N
  N))))) (B 2024012 (B 1866552 (B 1856892 (B 1856432 (B 1848472 (B 1848032 N N) N) (B 1856872 (B
  1856852 N N) N)) (B 1866092 (B 1865692 (B 1857692 N N) N) (B 1866512 (B 1866492 N N) N))) (B
  1876192 (B 1866972 (B 1866952 (B 1866932 N N) N) (B 1876172 (B 1875772 N N) N)) (B 2015612 (B
  1885032 (B 1885012 N N) N) (B 2023552 N N)))) (B 2042492 (B 2033692 (B 2031932 (B 2024872 (B
  2024432 N N) N) (B 2033232 (B 2032392 N N) N)) (B 2042052 (B 2041632 (B 2034112 N N) N) (B
  2042472 (B 2042092 N N) N))) (B 2051772 (B 2050492 (B 2042932 (B 2042512 N N) N) (B 2051732 (B
  2051312 N N) N)) (B 2053032 (B 2052592 (B 2052172 N N) N) (B 2060132 N N)))))) (B 2412932 (B
  2235672 (B 2218932 (B 2069812 (B 2060592 (B 2060572 (B 2060552 N N) N) (B 2069792 (B 2061012 N
  N) N)) (B 2209652 (B 2070652 (B 2070212 N N) N) (B 2218472 (B 2210092 N N) N))) (B 2227732 (B
  2226852 (B 2226392 (B 2219772 N N) N) (B 2227712 (B 2227312 N N) N)) (B 2229012 (B 2228572 (B
  2228172 N N) N) (B 2235652 N N)))) (B 2245792 (B 2237392 (B 2236132 (B 2236112 (B 2236092 N N)
  N) (B 2236572 (B 2236552 N N) N)) (B 2245352 (B 2245332 (B 2244932 N N) N) (B 2245752 (B
  2245392 N N) N))) (B 2254192 (B 2246212 (B 2246192 (B 2245812 N N) N) (B 2246652 (B 2246632 N
  N) N)) (B 2255432 (B 2255012 (B 2254632 N N) N) (B 2264252 N N))))) (B 2607832 (B 2439372 (B
  2422212 (B 2421732 (B 2420872 (B 2413392 N N) N) (B 2422172 (B 2421752 N N) N)) (B 2431012 (B
  2430552 (B 2422652 N N) N) (B 2439352 (B 2438972 N N) N))) (B 2440272 (B 2439812 (B 2439792 (B
  2439412 N N) N) (B 2440252 (B 2439832 N N) N)) (B 2449052 (B 2449032 (B 2448632 N N) N) (B
  2607412 N N)))) (B 2633872 (B 2625032 (B 2615792 (B 2615332 (B 2608272 N N) N) (B 2624592 (B
  2624172 N N) N)) (B 2633412 (B 2625452 (B 2625052 N N) N) (B 2633452 (B 2633432 N N) N))) (B
  2819052 (B 2801872 (B 2801432 (B 2643072 N N) N) (B 2818612 (B 2810252 N N) N)) (B 3004272 (B
  2827872 (B 2819072 N N) N) (B 3012652 N N)))))))

private def tree19 : NatTree :=
  (B 2042551 (B 1681311 (B 1477551 (B 1292351 (B 1245231 (B 1060451 (B 1041951 (B 1041931 (B
  838211 N N) N) (B 1051611 (B 1051171 N N) N)) (B 1227151 (B 1070531 (B 1070111 N N) N) (B
  1236831 N N))) (B 1264171 (B 1246091 (B 1245651 (B 1245251 N N) N) (B 1264151 (B 1254911 N N)
  N)) (B 1274251 (B 1273811 (B 1264191 N N) N) (B 1283491 N N)))) (B 1449411 (B 1431311 (B
  1330591 (B 1320931 (B 1302431 N N) N) (B 1430871 (B 1422071 N N) N)) (B 1440171 (B 1439711 (B
  1439691 N N) N) (B 1449391 N N))) (B 1458611 (B 1450251 (B 1450231 (B 1449791 N N) N) (B
  1458231 N N)) (B 1467871 (B 1459491 (B 1459071 N N) N) (B 1468311 N N))))) (B 1653111 (B
  1634151 (B 1515391 (B 1505711 (B 1496491 (B 1487231 N N) N) (B 1506571 (B 1505731 N N) N)) (B
  1625351 (B 1617411 (B 1616531 N N) N) (B 1625791 N N))) (B 1643431 (B 1643031 (B 1643011 (B
  1635071 N N) N) (B 1643411 (B 1643391 N N) N)) (B 1652651 (B 1643851 (B 1643471 N N) N) (B
  1653091 N N)))) (B 1671191 (B 1661551 (B 1653951 (B 1653551 (B 1653511 N N) N) (B 1654391 (B
  1653971 N N) N)) (B 1663231 (B 1662391 (B 1661951 N N) N) (B 1663631 N N))) (B 1672031 (B
  1671631 (B 1671571 (B 1671231 N N) N) (B 1672011 N N)) (B 1680851 (B 1673311 (B 1672491 N N)
  N) (B 1681251 N N)))))) (B 1866471 (B 1839171 (B 1820691 (B 1691391 (B 1690131 (B 1689731 (B
  1681711 N N) N) (B 1690931 (B 1690571 N N) N)) (B 1700631 (B 1699791 (B 1691811 N N) N) (B
  1709431 N N))) (B 1829931 (B 1829491 (B 1828631 (B 1828191 N N) N) (B 1829551 (B 1829511 N N)
  N)) (B 1837471 (B 1829971 (B 1829951 N N) N) (B 1838311 N N)))) (B 1856391 (B 1847551 (B
  1846771 (B 1846711 (B 1839231 N N) N) (B 1847231 (B 1847111 N N) N)) (B 1856011 (B 1847591 (B
  1847571 N N) N) (B 1856051 N N))) (B 1858551 (B 1857711 (B 1856851 (B 1856791 N N) N) (B
  1857731 N N)) (B 1865671 (B 1865631 (B 1865251 N N) N) (B 1865711 N N))))) (B 2023091 (B
  1884191 (B 1875331 (B 1867811 (B 1867351 (B 1866551 N N) N) (B 1875291 (B 1874551 N N) N)) (B
  1876191 (B 1876171 (B 1875391 N N) N) (B 1876211 N N))) (B 2013851 (B 1893831 (B 1885831 (B
  1885411 N N) N) (B 2005471 (B 1997551 N N) N)) (B 2022651 (B 2015631 (B 2015591 N N) N) (B
  2022671 N N)))) (B 2032811 (B 2024851 (B 2023551 (B 2023131 (B 2023111 N N) N) (B 2024011 (B
  2023571 N N) N)) (B 2032331 (B 2031931 (B 2025711 N N) N) (B 2032391 N N))) (B 2041211 (B
  2034111 (B 2033671 (B 2033211 N N) N) (B 2041191 N N)) (B 2042091 (B 2041671 (B 2041631 N N)
  N) (B 2042111 N N))))))) (B 2420431 (B 2227271 (B 2069431 (B 2059331 (B 2051271 (B 2050411 (B
  2043791 (B 2043331 N N) N) (B 2050871 (B 2050831 N N) N)) (B 2051751 (B 2051711 (B 2051291 N
  N) N) (B 2052191 N N))) (B 2060631 (B 2060091 (B 2059711 (B 2059351 N N) N) (B 2060551 (B
  2060191 N N) N)) (B 2061811 (B 2061011 (B 2060951 N N) N) (B 2061831 N N)))) (B 2209671 (B
  2192011 (B 2078251 (B 2070631 (B 2069791 N N) N) (B 2079431 (B 2078991 N N) N)) (B 2209631 (B
  2209191 (B 2208751 N N) N) (B 2209651 N N))) (B 2225951 (B 2218471 (B 2218431 (B 2218011 N N)
  N) (B 2220191 N N)) (B 2226431 (B 2226411 (B 2226371 N N) N) (B 2227251 N N))))) (B 2262631 (B
  2244091 (B 2236491 (B 2228551 (B 2228191 (B 2228171 N N) N) (B 2236051 (B 2235631 N N) N)) (B
  2237831 (B 2237371 (B 2236951 N N) N) (B 2238251 N N))) (B 2246631 (B 2244951 (B 2244911 (B
  2244871 N N) N) (B 2245831 (B 2245811 N N) N)) (B 2254991 (B 2254171 (B 2253791 N N) N) (B
  2255411 N N)))) (B 2411591 (B 2395731 (B 2264251 (B 2263451 (B 2263431 N N) N) (B 2395291 (B
  2387351 N N) N)) (B 2404551 (B 2396191 (B 2395751 N N) N) (B 2405431 N N))) (B 2413791 (B
  2412911 (B 2412491 (B 2412031 N N) N) (B 2413431 N N)) (B 2419991 (B 2414251 (B 2413831 N N)
  N) (B 2420411 N N)))))) (B 2614871 (B 2438991 (B 2430111 (B 2422171 (B 2421351 (B 2420891 (B
  2420871 N N) N) (B 2421791 (B 2421711 N N) N)) (B 2429651 (B 2429251 (B 2423031 N N) N) (B
  2429671 N N))) (B 2431411 (B 2430631 (B 2430571 (B 2430531 N N) N) (B 2431031 (B 2430991 N N)
  N)) (B 2431871 (B 2431451 (B 2431431 N N) N) (B 2438951 N N)))) (B 2457831 (B 2448571 (B
  2439871 (B 2439791 (B 2439331 N N) N) (B 2448191 (B 2440671 N N) N)) (B 2449031 (B 2448651 (B
  2448591 N N) N) (B 2449071 N N))) (B 2598571 (B 2589331 (B 2581831 (B 2580951 N N) N) (B
  2590631 N N)) (B 2606511 (B 2599451 (B 2598591 N N) N) (B 2607431 N N))))) (B 2802291 (B
  2625031 (B 2623731 (B 2616191 (B 2615751 (B 2615331 N N) N) (B 2623691 (B 2616251 N N) N)) (B
  2624191 (B 2624151 (B 2624131 N N) N) (B 2624611 N N))) (B 2775871 (B 2642291 (B 2634671 (B
  2633811 N N) N) (B 2642671 N N)) (B 2801411 (B 2793071 (B 2784671 N N) N) (B 2801871 N N))))
  (B 3003391 (B 2819031 (B 2810671 (B 2809351 (B 2808911 N N) N) (B 2818191 (B 2817751 N N) N))
  (B 2827831 (B 2827431 (B 2827031 N N) N) (B 2836291 N N))) (B 3021891 (B 3012191 (B 3004291 (B
  3004271 N N) N) (B 3013071 N N)) (B 3207091 (B 3206691 (B 3206671 N N) N) (B 3400691 N
  N))))))))

private def tree21 : NatTree :=
  (B 1884170 (B 1487190 (B 1264550 (B 1078930 (B 1024290 (B 847030 (B 829390 (B 643310 (B 634470
  (B 449250 N N) N) (B 828950 N N)) (B 838630 (B 838210 (B 837750 N N) N) (B 847010 N N))) (B
  857550 (B 856690 (B 856290 (B 847450 N N) N) (B 856710 N N)) (B 884870 (B 875630 (B 875610 N
  N) N) (B 894530 N N)))) (B 1050770 (B 1041070 (B 1032690 (B 1032250 (B 1032230 N N) N) (B
  1033530 N N)) (B 1042370 (B 1041910 (B 1041530 N N) N) (B 1050730 N N))) (B 1060850 (B 1051190
  (B 1051170 (B 1051150 N N) N) (B 1060390 N N)) (B 1070530 (B 1061270 N N) (B 1070950 N N)))))
  (B 1236850 (B 1226690 (B 1098690 (B 1088570 (B 1079790 (B 1079330 N N) N) (B 1089010 N N)) (B
  1117170 (B 1107930 (B 1107510 N N) N) (B 1226270 N N))) (B 1235950 (B 1227170 (B 1227150 (B
  1226710 N N) N) (B 1235530 N N)) (B 1236390 (B 1235990 N N) (B 1236810 N N)))) (B 1246930 (B
  1245250 (B 1244790 (B 1237690 (B 1237250 N N) N) (B 1244810 N N)) (B 1246490 (B 1246070 (B
  1245690 N N) N) (B 1246530 N N))) (B 1255310 (B 1254470 (B 1254430 (B 1254070 N N) N) (B
  1254870 N N)) (B 1255770 (B 1255350 N N) (B 1264150 N N)))))) (B 1430870 (B 1301570 (B 1282690
  (B 1273430 (B 1273390 (B 1265430 (B 1265010 N N) N) (B 1273410 N N)) (B 1282630 (B 1274230 (B
  1273850 N N) N) (B 1282650 N N))) (B 1292310 (B 1283470 (B 1283090 (B 1283050 N N) N) (B
  1283490 N N)) (B 1293590 (B 1293170 (B 1292730 N N) N) (B 1301170 N N)))) (B 1412810 (B
  1311650 (B 1302850 (B 1302010 (B 1301590 N N) N) (B 1311210 N N)) (B 1339810 (B 1321330 (B
  1320890 N N) N) (B 1412790 N N))) (B 1430010 (B 1422490 (B 1421610 (B 1413230 N N) N) (B
  1429970 N N)) (B 1430430 (B 1430410 N N) (B 1430470 N N))))) (B 1458170 (B 1448110 (B 1440110
  (B 1439230 (B 1438850 (B 1431310 N N) N) (B 1440090 N N)) (B 1441010 (B 1440570 (B 1440150 N
  N) N) (B 1441410 N N))) (B 1449410 (B 1448930 (B 1448510 (B 1448490 N N) N) (B 1448950 N N))
  (B 1449770 (B 1449430 N N) (B 1457770 N N)))) (B 1469570 (B 1459930 (B 1459050 (B 1458630 (B
  1458590 N N) N) (B 1459470 N N)) (B 1468310 (B 1467470 (B 1467030 N N) N) (B 1468710 N N))) (B
  1478390 (B 1477110 (B 1477090 (B 1469590 N N) N) (B 1477550 N N)) (B 1486750 (B 1479250 N N)
  (B 1486810 N N))))))) (B 1672010 (B 1642930 (B 1624490 (B 1615650 (B 1505270 (B 1496430 (B
  1487650 (B 1487630 N N) N) (B 1496470 N N)) (B 1598890 (B 1514950 (B 1506550 N N) N) (B
  1608150 N N))) (B 1617390 (B 1616950 (B 1616510 (B 1616090 N N) N) (B 1616970 N N)) (B 1624030
  (B 1624010 (B 1617410 N N) N) (B 1624470 N N)))) (B 1634170 (B 1633310 (B 1626230 (B 1625770
  (B 1624930 N N) N) (B 1626630 N N)) (B 1633770 (B 1633730 (B 1633710 N N) N) (B 1634130 N N)))
  (B 1636310 (B 1635030 (B 1634590 (B 1634570 N N) N) (B 1635050 N N)) (B 1642570 (B 1642550 N
  N) (B 1642590 N N))))) (B 1653930 (B 1652270 (B 1644250 (B 1643470 (B 1643390 (B 1643030 N N)
  N) (B 1643810 N N)) (B 1645570 (B 1645130 (B 1644310 N N) N) (B 1652210 N N))) (B 1652710 (B
  1652650 (B 1652630 (B 1652310 N N) N) (B 1652670 N N)) (B 1653170 (B 1653090 N N) (B 1653570 N
  N)))) (B 1663170 (B 1661930 (B 1661470 (B 1661090 (B 1654390 N N) N) (B 1661870 N N)) (B
  1662790 (B 1662750 (B 1662330 N N) N) (B 1662810 N N))) (B 1670790 (B 1663630 (B 1663210 (B
  1663190 N N) N) (B 1670750 N N)) (B 1671550 (B 1671190 N N) (B 1671630 N N)))))) (B 1829470 (B
  1803050 (B 1689290 (B 1680430 (B 1673330 (B 1673290 (B 1672430 N N) N) (B 1680410 N N)) (B
  1681250 (B 1680810 (B 1680790 N N) N) (B 1681270 N N))) (B 1699330 (B 1690910 (B 1690090 (B
  1690050 N N) N) (B 1691350 N N)) (B 1709410 (B 1708990 (B 1699710 N N) N) (B 1802630 N N))))
  (B 1820250 (B 1811470 (B 1810570 (B 1810550 (B 1809670 N N) N) (B 1811010 N N)) (B 1819390 (B
  1819350 (B 1811850 N N) N) (B 1819790 N N))) (B 1828190 (B 1827750 (B 1827730 (B 1827330 N N)
  N) (B 1828170 N N)) (B 1828630 (B 1828210 N N) (B 1828650 N N))))) (B 1855950 (B 1846290 (B
  1838290 (B 1837410 (B 1837010 (B 1829930 N N) N) (B 1837470 N N)) (B 1839190 (B 1838750 (B
  1838710 N N) N) (B 1840470 N N))) (B 1848430 (B 1847970 (B 1847090 (B 1846710 N N) N) (B
  1848410 N N)) (B 1849290 (B 1848470 N N) (B 1855910 N N)))) (B 1866910 (B 1856870 (B 1856370
  (B 1856350 (B 1856330 N N) N) (B 1856810 N N)) (B 1866450 (B 1864810 (B 1858510 N N) N) (B
  1866890 N N))) (B 1876170 (B 1874870 (B 1874450 (B 1867330 N N) N) (B 1874910 N N)) (B 1884110
  (B 1876570 N N) (B 1884130 N N)))))))) (B 2411190 (B 2060570 (B 2032790 (B 2014730 (B 2006330
  (B 1988270 (B 1884970 (B 1884530 (B 1884510 N N) N) (B 1893790 N N)) (B 2005010 (B 1996670 (B
  1996650 N N) N) (B 2005890 N N))) (B 2012950 (B 2007630 (B 2007210 (B 2006350 N N) N) (B
  2012510 N N)) (B 2014330 (B 2014290 (B 2013830 N N) N) (B 2014710 N N)))) (B 2025250 (B
  2023090 (B 2022250 (B 2021790 (B 2014750 N N) N) (B 2022630 N N)) (B 2024410 (B 2023950 (B
  2023510 N N) N) (B 2024810 N N))) (B 2031890 (B 2031050 (B 2025290 (B 2025270 N N) N) (B
  2031450 N N)) (B 2032350 (B 2032330 N N) (B 2032410 N N))))) (B 2043810 (B 2041990 (B 2040710
  (B 2040350 (B 2040330 (B 2033630 N N) N) (B 2040370 N N)) (B 2041590 (B 2041250 (B 2041170 N
  N) N) (B 2041630 N N))) (B 2042870 (B 2042430 (B 2042090 (B 2042050 N N) N) (B 2042450 N N))
  (B 2042970 (B 2042890 N N) (B 2043330 N N)))) (B 2059250 (B 2050890 (B 2050410 (B 2050050 (B
  2049990 N N) N) (B 2050430 N N)) (B 2058870 (B 2052990 (B 2051250 N N) N) (B 2058890 N N))) (B
  2060110 (B 2060050 (B 2059810 (B 2059670 N N) N) (B 2060070 N N)) (B 2060510 (B 2060490 N N)
  (B 2060530 N N)))))) (B 2225510 (B 2199510 (B 2070190 (B 2068950 (B 2068510 (B 2061450 (B
  2060950 N N) N) (B 2068530 N N)) (B 2069730 (B 2069330 (B 2069290 N N) N) (B 2069750 N N))) (B
  2079050 (B 2078250 (B 2077450 (B 2077410 N N) N) (B 2078570 N N)) (B 2191550 (B 2088230 (B
  2079410 N N) N) (B 2199490 N N)))) (B 2210910 (B 2207870 (B 2201250 (B 2200810 (B 2199950 N N)
  N) (B 2207430 N N)) (B 2210090 (B 2209630 (B 2207890 N N) N) (B 2210490 N N))) (B 2217570 (B
  2217110 (B 2216710 (B 2216250 N N) N) (B 2217130 N N)) (B 2218410 (B 2217990 N N) (B 2218870 N
  N))))) (B 2245330 (B 2236030 (B 2234790 (B 2227670 (B 2225970 (B 2225530 N N) N) (B 2234750 N
  N)) (B 2235590 (B 2235250 (B 2235190 N N) N) (B 2235610 N N))) (B 2244030 (B 2236490 (B
  2236070 (B 2236050 N N) N) (B 2236510 N N)) (B 2244410 (B 2244070 N N) (B 2244870 N N)))) (B
  2393970 (B 2263350 (B 2254110 (B 2253690 (B 2246190 N N) N) (B 2254130 N N)) (B 2385590 (B
  2378090 (B 2263770 N N) N) (B 2386910 N N))) (B 2404510 (B 2402790 (B 2402330 (B 2394430 N N)
  N) (B 2404110 N N)) (B 2410730 (B 2410270 N N) (B 2411150 N N))))))) (B 2783770 (B 2457390 (B
  2429270 (B 2421270 (B 2412530 (B 2412050 (B 2411590 (B 2411570 N N) N) (B 2412490 N N)) (B
  2414250 (B 2413410 (B 2412950 N N) N) (B 2419950 N N))) (B 2428810 (B 2421730 (B 2421690 (B
  2421330 N N) N) (B 2422590 N N)) (B 2429210 (B 2429190 (B 2428830 N N) N) (B 2429230 N N))))
  (B 2438910 (B 2430570 (B 2429690 (B 2429650 (B 2429290 N N) N) (B 2430130 N N)) (B 2431810 (B
  2431370 (B 2430950 N N) N) (B 2438890 N N))) (B 2448570 (B 2447730 (B 2439750 (B 2438950 N N)
  N) (B 2447810 N N)) (B 2449430 (B 2449030 N N) (B 2449450 N N))))) (B 2615750 (B 2604730 (B
  2590190 (B 2580070 (B 2467050 (B 2457830 N N) N) (B 2588870 N N)) (B 2597670 (B 2596810 (B
  2596370 N N) N) (B 2598110 N N))) (B 2614850 (B 2607810 (B 2605190 (B 2604750 N N) N) (B
  2614430 N N)) (B 2615310 (B 2615290 N N) (B 2615730 N N)))) (B 2633810 (B 2625850 (B 2624110
  (B 2623270 (B 2616190 N N) N) (B 2624970 N N)) (B 2633370 (B 2633350 (B 2632910 N N) N) (B
  2633430 N N))) (B 2652270 (B 2642650 (B 2642590 (B 2642190 N N) N) (B 2643050 N N)) (B 2767050
  (B 2749410 N N) (B 2782910 N N)))))) (B 2836630 (B 2809370 (B 2800530 (B 2791730 (B 2790830 (B
  2784690 (B 2783810 N N) N) (B 2791270 N N)) (B 2800110 (B 2799650 (B 2793030 N N) N) (B
  2800510 N N))) (B 2808450 (B 2801830 (B 2800970 (B 2800570 N N) N) (B 2802290 N N)) (B 2808910
  (B 2808890 (B 2808470 N N) N) (B 2808930 N N)))) (B 2819470 (B 2818130 (B 2817690 (B 2810650
  (B 2809390 N N) N) (B 2817730 N N)) (B 2819010 (B 2818650 (B 2818610 N N) N) (B 2819050 N N)))
  (B 2827010 (B 2826970 (B 2826590 (B 2819890 N N) N) (B 2826990 N N)) (B 2827810 (B 2827430 N
  N) (B 2836230 N N))))) (B 3021430 (B 3002510 (B 2977810 (B 2976930 (B 2969430 (B 2836670 N N)
  N) (B 2977370 N N)) (B 2994550 (B 2994130 (B 2986190 N N) N) (B 2994990 N N))) (B 3012210 (B
  3011770 (B 3011750 (B 3004230 N N) N) (B 3012170 N N)) (B 3012630 (B 3012610 N N) (B 3013050 N
  N)))) (B 3198290 (B 3189890 (B 3188150 (B 3180670 (B 3022290 N N) N) (B 3188590 N N)) (B
  3197430 (B 3197390 (B 3196970 N N) N) (B 3197830 N N))) (B 3390990 (B 3206250 (B 3206230 (B
  3206210 N N) N) (B 3215450 N N)) (B 3400670 (B 3391870 N N) (B 3594290 N N)))))))))

@[inline]
private def allLe (hi : ℕ) (f : ℕ → Bool) : Bool :=
  f 0 && (hi < 1 || f 1) && (hi < 2 || f 2) && (hi < 3 || f 3) &&
  (hi < 4 || f 4) && (hi < 5 || f 5)

@[inline]
private def pack5 (c1 c2 c3 c4 c5 : ℕ) : ℕ :=
  c1 + 21 * (c2 + 21 * (c3 + 21 * (c4 + 21 * c5)))

@[inline]
private def sqDiff10 (x : ℕ) : ℕ :=
  if x ≥ 10 then (x - 10) * (x - 10) else (10 - x) * (10 - x)

private def checkV1Vec (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : ℕ) : Bool :=
  let c0 := v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3 + v4 * v4 + v5 * v5 +
    v6 * v6 + v7 * v7 + v8 * v8 + v9 * v9 + v10 * v10
  let c1 := v0 * v1 + v1 * v2 + v2 * v3 + v3 * v4 + v4 * v5 + v5 * v6 +
    v6 * v7 + v7 * v8 + v8 * v9 + v9 * v10 + v10 * v0
  if c1 > 20 then true else
  let c2 := v0 * v2 + v1 * v3 + v2 * v4 + v3 * v5 + v4 * v6 + v5 * v7 +
    v6 * v8 + v7 * v9 + v8 * v10 + v9 * v0 + v10 * v1
  if c2 > 20 then true else
  let c3 := v0 * v3 + v1 * v4 + v2 * v5 + v3 * v6 + v4 * v7 + v5 * v8 +
    v6 * v9 + v7 * v10 + v8 * v0 + v9 * v1 + v10 * v2
  if c3 > 20 then true else
  let c4 := v0 * v4 + v1 * v5 + v2 * v6 + v3 * v7 + v4 * v8 + v5 * v9 +
    v6 * v10 + v7 * v0 + v8 * v1 + v9 * v2 + v10 * v3
  if c4 > 20 then true else
  let c5 := v0 * v5 + v1 * v6 + v2 * v7 + v3 * v8 + v4 * v9 + v5 * v10 +
    v6 * v0 + v7 * v1 + v8 * v2 + v9 * v3 + v10 * v4
  if c5 > 20 then true else
  let var := sqDiff10 c1 + sqDiff10 c2 + sqDiff10 c3 + sqDiff10 c4 + sqDiff10 c5
  let key := pack5 c1 c2 c3 c4 c5
  if c0 == 11 then var ≤ 5
  else if c0 == 13 then var ≤ 4
  else if c0 == 15 then var ≤ 15 && tree15.mem key
  else if c0 == 17 then var ≤ 54 && tree17.mem key
  else if c0 == 19 then var ≤ 117 && tree19.mem key
  else if c0 == 21 then tree21.mem key
  else true

private def isB1NormVec (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : ℕ) : Bool :=
  (v0 == 2 && v1 == 2) &&
  ((v2 == 0 && v3 == 0 && v4 == 0 && v5 == 2 && v6 == 0 && v7 == 1 && v8 == 2 &&
      v9 == 0 && v10 == 2) ||
   (v2 == 0 && v3 == 2 && v4 == 1 && v5 == 0 && v6 == 2 && v7 == 0 && v8 == 0 &&
      v9 == 0 && v10 == 2) ||
   (v2 == 2 && v3 == 0 && v4 == 0 && v5 == 0 && v6 == 2 && v7 == 0 && v8 == 1 &&
      v9 == 2 && v10 == 0) ||
   (v2 == 2 && v3 == 0 && v4 == 2 && v5 == 1 && v6 == 0 && v7 == 2 && v8 == 0 &&
      v9 == 0 && v10 == 0))

private def checkV2Vec (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : ℕ) : Bool :=
  let c0 := v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3 + v4 * v4 + v5 * v5 +
    v6 * v6 + v7 * v7 + v8 * v8 + v9 * v9 + v10 * v10
  let c1 := v0 * v1 + v1 * v2 + v2 * v3 + v3 * v4 + v4 * v5 + v5 * v6 +
    v6 * v7 + v7 * v8 + v8 * v9 + v9 * v10 + v10 * v0
  if c1 > 20 then true else
  let c2 := v0 * v2 + v1 * v3 + v2 * v4 + v3 * v5 + v4 * v6 + v5 * v7 +
    v6 * v8 + v7 * v9 + v8 * v10 + v9 * v0 + v10 * v1
  if c2 > 20 then true else
  let c3 := v0 * v3 + v1 * v4 + v2 * v5 + v3 * v6 + v4 * v7 + v5 * v8 +
    v6 * v9 + v7 * v10 + v8 * v0 + v9 * v1 + v10 * v2
  if c3 > 20 then true else
  let c4 := v0 * v4 + v1 * v5 + v2 * v6 + v3 * v7 + v4 * v8 + v5 * v9 +
    v6 * v10 + v7 * v0 + v8 * v1 + v9 * v2 + v10 * v3
  if c4 > 20 then true else
  let c5 := v0 * v5 + v1 * v6 + v2 * v7 + v3 * v8 + v4 * v9 + v5 * v10 +
    v6 * v0 + v7 * v1 + v8 * v2 + v9 * v3 + v10 * v4
  if c5 > 20 then true else
  if c0 == 21 && c1 == 10 && c2 == 10 && c3 == 10 && c4 == 10 && c5 == 10 then
    isB1NormVec v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  else
  let var := sqDiff10 c1 + sqDiff10 c2 + sqDiff10 c3 + sqDiff10 c4 + sqDiff10 c5
  let d1 := 20 - c1; let d2 := 20 - c2; let d3 := 20 - c3; let d4 := 20 - c4; let d5 := 20 - c5
  let checkT (t : NatTree) : Bool :=
    !(t.mem (pack5 d1 d2 d3 d4 d5)) &&
    !(t.mem (pack5 d2 d4 d5 d3 d1)) &&
    !(t.mem (pack5 d3 d5 d2 d1 d4)) &&
    !(t.mem (pack5 d4 d3 d1 d5 d2)) &&
    !(t.mem (pack5 d5 d1 d4 d2 d3))
  if c0 == 31 then var > 5
  else if c0 == 29 then var > 4
  else if c0 == 27 then (if var > 15 then true else checkT tree15)
  else if c0 == 25 then (if var > 54 then true else checkT tree17)
  else if c0 == 23 then (if var > 117 then true else checkT tree19)
  else if c0 == 21 then checkT tree21
  else true

private def checkStepMid (k : ℕ) (hi_sq m1 r s v : ℕ)
    (cont : ℕ → ℕ → ℕ → Bool) : Bool :=
  let r' := r - v
  let s' := s + v * v
  if s' + r' ≤ hi_sq && r' ≤ k * m1 then
    allLe (min r' m1) (cont r' s')
  else true

private def checkStepEnd (lo_sq hi_sq m1 r s v : ℕ)
    (cont : ℕ → Bool) : Bool :=
  let v10 := r - v
  let s10 := s + v * v + v10 * v10
  if v10 ≤ m1 && lo_sq ≤ s10 && s10 ≤ hi_sq then
    cont v10
  else true

private def checkRangeStep
    (checkVec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (lo_sq hi_sq m0 m1 v2 : ℕ) : Bool :=
  checkStepMid 8 hi_sq m1 (11 - m0 - m1) (m0 * m0 + m1 * m1) v2 fun r2 s2 v3 =>
  checkStepMid 7 hi_sq m1 r2 s2 v3 fun r3 s3 v4 =>
  checkStepMid 6 hi_sq m1 r3 s3 v4 fun r4 s4 v5 =>
  checkStepMid 5 hi_sq m1 r4 s4 v5 fun r5 s5 v6 =>
  checkStepMid 4 hi_sq m1 r5 s5 v6 fun r6 s6 v7 =>
  checkStepMid 3 hi_sq m1 r6 s6 v7 fun r7 s7 v8 =>
  checkStepMid 2 hi_sq m1 r7 s7 v8 fun r8 s8 v9 =>
  checkStepEnd lo_sq hi_sq m1 r8 s8 v9 fun v10 =>
  checkVec m0 m1 v2 v3 v4 v5 v6 v7 v8 v9 v10

private def checkRange
    (checkVec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (lo_sq hi_sq m0 m1 : ℕ) : Bool :=
  if m1 ≥ 1 && m0 * m0 + m1 * m1 + (11 - m0 - m1) ≤ hi_sq && 11 - m0 - m1 ≤ 9 * m1 then
    allLe (min (11 - m0 - m1) m1) (checkRangeStep checkVec lo_sq hi_sq m0 m1)
  else true

private theorem t_v1_m1 : checkRange checkV1Vec 11 21 1 1 = true := by decide
private theorem t_v1_m2 : allLe 2 (checkRange checkV1Vec 11 21 2) = true := by decide
private theorem t_v1_m3 : allLe 3 (checkRange checkV1Vec 11 21 3) = true := by decide

private theorem t_v2_m5 : allLe 5 (checkRange checkV2Vec 21 31 5) = true := by decide
private theorem t_v2_m4 : allLe 4 (checkRange checkV2Vec 21 31 4) = true := by decide
private theorem t_v2_m3_0 : checkRange checkV2Vec 21 31 3 0 = true := by decide
private theorem t_v2_m3_1 : checkRange checkV2Vec 21 31 3 1 = true := by decide
private theorem t_v2_m3_2_0 : checkRangeStep checkV2Vec 21 31 3 2 0 = true := by decide
private theorem t_v2_m3_2_1 : checkRangeStep checkV2Vec 21 31 3 2 1 = true := by decide
private theorem t_v2_m3_2_2 : checkRangeStep checkV2Vec 21 31 3 2 2 = true := by decide
private theorem t_v2_m3_3 : checkRange checkV2Vec 21 31 3 3 = true := by decide
private theorem t_v2_m2_0 : checkRange checkV2Vec 21 31 2 0 = true := by decide
private theorem t_v2_m2_1 : checkRange checkV2Vec 21 31 2 1 = true := by decide
private theorem t_v2_m2_2_0 : checkRangeStep checkV2Vec 21 31 2 2 0 = true := by decide
private theorem t_v2_m2_2_1 : checkRangeStep checkV2Vec 21 31 2 2 1 = true := by decide
private theorem t_v2_m2_2_2 : checkRangeStep checkV2Vec 21 31 2 2 2 = true := by decide

private lemma t_v2_m3 : allLe 3 (checkRange checkV2Vec 21 31 3) = true := by
  have hm32 : checkRange checkV2Vec 21 31 3 2 = true := by
    simp only [checkRange, show (2 ≥ 1 && 3 * 3 + 2 * 2 + (11 - 3 - 2) ≤ 31 &&
      11 - 3 - 2 ≤ 9 * 2) = true by decide, ↓reduceIte, allLe,
      show min (11 - 3 - 2) 2 = 2 by decide, t_v2_m3_2_0, t_v2_m3_2_1, t_v2_m3_2_2]
    decide
  unfold allLe
  simp only [t_v2_m3_0, t_v2_m3_1, hm32, t_v2_m3_3]
  decide

private lemma t_v2_m2 : allLe 2 (checkRange checkV2Vec 21 31 2) = true := by
  have hm22 : checkRange checkV2Vec 21 31 2 2 = true := by
    simp only [checkRange, show (2 ≥ 1 && 2 * 2 + 2 * 2 + (11 - 2 - 2) ≤ 31 &&
      11 - 2 - 2 ≤ 9 * 2) = true by decide, ↓reduceIte, allLe,
      show min (11 - 2 - 2) 2 = 2 by decide, t_v2_m2_2_0, t_v2_m2_2_1, t_v2_m2_2_2]
    decide
  unfold allLe
  simp only [t_v2_m2_0, t_v2_m2_1, hm22]
  decide

private lemma allLe_apply {hi : ℕ} (hhi : hi ≤ 5) {f : ℕ → Bool} (hf : allLe hi f = true)
    {x : ℕ} (hx : x ≤ hi) : f x = true := by
  unfold allLe at hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
  rcases hf with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  have hx5 : x ≤ 5 := le_trans hx hhi
  interval_cases x
  · exact h0
  · exact h1.resolve_left (by omega)
  · exact h2.resolve_left (by omega)
  · exact h3.resolve_left (by omega)
  · exact h4.resolve_left (by omega)
  · exact h5.resolve_left (by omega)

private lemma checkStepMid_sound {k hi_sq m1 r_next s v v' : ℕ}
    {cont : ℕ → ℕ → ℕ → Bool}
    (h1 : (s + v * v) + r_next ≤ hi_sq) (h2 : r_next ≤ k * m1)
    (hv' : v' ≤ m1) (hv'_r : v' ≤ r_next) (hm1 : m1 ≤ 5)
    (h : checkStepMid k hi_sq m1 (v + r_next) s v cont = true) :
    cont r_next (s + v * v) v' = true := by
  unfold checkStepMid at h
  dsimp only at h
  rw [Nat.add_sub_cancel_left] at h
  have hall : allLe (min r_next m1) (cont r_next (s + v * v)) = true := by
    simpa [h1, h2] using h
  exact allLe_apply (min_le_right _ _ |>.trans hm1) hall (le_min hv'_r hv')

private lemma checkStepEnd_sound {lo_sq hi_sq m1 r_next s v : ℕ} {cont : ℕ → Bool}
    (h1 : r_next ≤ m1)
    (h2 : lo_sq ≤ (s + v * v) + r_next * r_next)
    (h3 : (s + v * v) + r_next * r_next ≤ hi_sq)
    (h : checkStepEnd lo_sq hi_sq m1 (v + r_next) s v cont = true) :
    cont r_next = true := by
  unfold checkStepEnd at h
  dsimp only at h
  rw [Nat.add_sub_cancel_left] at h
  simpa [h1, h2, h3] using h

private lemma checkRange_sound
    (checkVec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    {lo_sq hi_sq x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℕ}
    (hx1 : 1 ≤ x1) (hx10 : x1 ≤ x0) (hx0 : x0 ≤ 5)
    (hle2 : x2 ≤ x1) (hle3 : x3 ≤ x1) (hle4 : x4 ≤ x1) (hle5 : x5 ≤ x1)
    (hle6 : x6 ≤ x1) (hle7 : x7 ≤ x1) (hle8 : x8 ≤ x1) (hle9 : x9 ≤ x1) (hle10 : x10 ≤ x1)
    (hsum : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 = 11)
    (hlo : lo_sq ≤ x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5 +
      x6 * x6 + x7 * x7 + x8 * x8 + x9 * x9 + x10 * x10)
    (hhi : x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5 +
      x6 * x6 + x7 * x7 + x8 * x8 + x9 * x9 + x10 * x10 ≤ hi_sq)
    (hchk : checkRange checkVec lo_sq hi_sq x0 x1 = true) :
    checkVec x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 = true := by
  have hsq2 : x2 ≤ x2 * x2 := Nat.le_mul_self x2
  have hsq3 : x3 ≤ x3 * x3 := Nat.le_mul_self x3
  have hsq4 : x4 ≤ x4 * x4 := Nat.le_mul_self x4
  have hsq5 : x5 ≤ x5 * x5 := Nat.le_mul_self x5
  have hsq6 : x6 ≤ x6 * x6 := Nat.le_mul_self x6
  have hsq7 : x7 ≤ x7 * x7 := Nat.le_mul_self x7
  have hsq8 : x8 ≤ x8 * x8 := Nat.le_mul_self x8
  have hsq9 : x9 ≤ x9 * x9 := Nat.le_mul_self x9
  have hsq10 : x10 ≤ x10 * x10 := Nat.le_mul_self x10
  have hm_le5 : x1 ≤ 5 := le_trans hx10 hx0
  have hr1 : 11 - x0 - x1 = x2 + (x3 + (x4 + (x5 + (x6 + (x7 + (x8 + (x9 + x10))))))) := by
    rw [Nat.sub_sub]; exact Nat.sub_eq_of_eq_add (by linarith)
  have hg1 : x1 ≥ 1 ∧ x0 * x0 + x1 * x1 + (11 - x0 - x1) ≤ hi_sq ∧ 11 - x0 - x1 ≤ 9 * x1 :=
    ⟨hx1, by linarith, by linarith⟩
  have hif3 : ∀ {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] {a b : Bool},
      p → q → r → (if (decide p && decide q && decide r) = true then a else b) = a := by
    intro p q r _ _ _ a b hp hq hr; simp [hp, hq, hr]
  unfold checkRange at hchk
  have hall2 : allLe (min (11 - x0 - x1) x1)
      (checkRangeStep checkVec lo_sq hi_sq x0 x1) = true := by
    rwa [hif3 hg1.1 hg1.2.1 hg1.2.2] at hchk
  have hstep2 := allLe_apply (min_le_right _ _ |>.trans hm_le5) hall2
    (x := x2) (le_min (by linarith) hle2)
  unfold checkRangeStep at hstep2
  rw [hr1] at hstep2
  have hstep3 := checkStepMid_sound (k := 8) (v' := x3) (by linarith) (by linarith)
    hle3 (by linarith) hm_le5 hstep2
  have hstep4 := checkStepMid_sound (k := 7) (v' := x4) (by linarith) (by linarith)
    hle4 (by linarith) hm_le5 hstep3
  have hstep5 := checkStepMid_sound (k := 6) (v' := x5) (by linarith) (by linarith)
    hle5 (by linarith) hm_le5 hstep4
  have hstep6 := checkStepMid_sound (k := 5) (v' := x6) (by linarith) (by linarith)
    hle6 (by linarith) hm_le5 hstep5
  have hstep7 := checkStepMid_sound (k := 4) (v' := x7) (by linarith) (by linarith)
    hle7 (by linarith) hm_le5 hstep6
  have hstep8 := checkStepMid_sound (k := 3) (v' := x8) (by linarith) (by linarith)
    hle8 (by linarith) hm_le5 hstep7
  have hstep9 := checkStepMid_sound (k := 2) (v' := x9) (by linarith) (by linarith)
    hle9 (by linarith) hm_le5 hstep8
  exact checkStepEnd_sound hle10 (by linarith) (by linarith) hstep9


private def c0_11 (v : ZMod 11 → ℕ) : ℕ :=
  ∑ r : ZMod 11, v r * v r

/-- Cyclic autocorrelation `∑ r, v (r + s) * v r` at shift `s : ZMod 11`. -/
def cs11 (v : ZMod 11 → ℕ) (s : ZMod 11) : ℕ :=
  ∑ r : ZMod 11, v (r + s) * v r

lemma cs11_def (v : ZMod 11 → ℕ) (s : ZMod 11) :
    cs11 v s = ∑ r : ZMod 11, v (r + s) * v r := by
  unfold cs11; rfl

private lemma cs11_zero (v : ZMod 11 → ℕ) : cs11 v 0 = c0_11 v := by
  simp [cs11, c0_11]

private lemma cs11_neg (v : ZMod 11 → ℕ) (s : ZMod 11) : cs11 v (-s) = cs11 v s := by
  unfold cs11
  calc
    ∑ r : ZMod 11, v (r + -s) * v r
        = ∑ r : ZMod 11, v r * v (r + s) :=
          Fintype.sum_equiv (Equiv.addRight (-s)) _ (fun r ↦ v r * v (r + s))
            (fun r ↦ by simp [Equiv.addRight])
    _ = ∑ r : ZMod 11, v (r + s) * v r := by
          refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private def affineEquiv (a : (ZMod 11)ˣ) (b : ZMod 11) : ZMod 11 ≃ ZMod 11 where
  toFun r := a.1 * r + b
  invFun r := a⁻¹.1 * (r - b)
  left_inv r := by
    calc
      a⁻¹.1 * (a.1 * r + b - b) = (a⁻¹.1 * a.1) * r := by ring
      _ = r := by simp
  right_inv r := by
    calc
      a.1 * (a⁻¹.1 * (r - b)) + b = (a.1 * a⁻¹.1) * (r - b) + b := by ring
      _ = r := by simp

private lemma zmod11_unit_mul_ne_zero (a : (ZMod 11)ˣ) {s : ZMod 11} (hs : s ≠ 0) :
    a.1 * s ≠ 0 := by
  intro h
  have h1 : a⁻¹.1 * (a.1 * s) = 0 := by rw [h, mul_zero]
  have h2 : a⁻¹.1 * (a.1 * s) = s := by rw [← mul_assoc]; simp
  exact hs (h2.symm.trans h1)

private def unitOfNeZero (r : ZMod 11) (hr : r ≠ 0) : (ZMod 11)ˣ :=
  match h : r.val with
  | 1 => ⟨1, 1, by decide, by decide⟩
  | 2 => ⟨2, 6, by decide, by decide⟩
  | 3 => ⟨3, 4, by decide, by decide⟩
  | 4 => ⟨4, 3, by decide, by decide⟩
  | 5 => ⟨5, 9, by decide, by decide⟩
  | 6 => ⟨6, 2, by decide, by decide⟩
  | 7 => ⟨7, 8, by decide, by decide⟩
  | 8 => ⟨8, 7, by decide, by decide⟩
  | 9 => ⟨9, 5, by decide, by decide⟩
  | 10 => ⟨10, 10, by decide, by decide⟩
  | 0 => False.elim (hr (by rw [← ZMod.natCast_zmod_val r, h, Nat.cast_zero]))
  | _ + 11 => False.elim (by have := ZMod.val_lt r; omega)

private lemma zmod11_cases (r : ZMod 11) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
    r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by
  have h : r.val < 11 := ZMod.val_lt r
  have hv : (r.val : ZMod 11) = r := ZMod.natCast_zmod_val r
  interval_cases r.val
  · left; rw [← hv]; decide
  · right; left; rw [← hv]; decide
  · right; right; left; rw [← hv]; decide
  · right; right; right; left; rw [← hv]; decide
  · right; right; right; right; left; rw [← hv]; decide
  · right; right; right; right; right; left; rw [← hv]; decide
  · right; right; right; right; right; right; left; rw [← hv]; decide
  · right; right; right; right; right; right; right; left; rw [← hv]; decide
  · right; right; right; right; right; right; right; right; left; rw [← hv]; decide
  · right; right; right; right; right; right; right; right; right; left; rw [← hv]; decide
  · right; right; right; right; right; right; right; right; right; right; rw [← hv]; decide

private lemma unitOfNeZero_val (r : ZMod 11) (hr : r ≠ 0) :
    (unitOfNeZero r hr).1 = r := by
  rcases zmod11_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hr
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private lemma zmod11_unit_cases (a : (ZMod 11)ˣ) :
    a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 ∨ a.1 = 4 ∨ a.1 = 5 ∨
      a.1 = 6 ∨ a.1 = 7 ∨ a.1 = 8 ∨ a.1 = 9 ∨ a.1 = 10 := by
  have ha : a.1 * a⁻¹.1 = 1 := a.mul_inv
  rcases zmod11_cases a.1 with h | h | h | h | h | h | h | h | h | h | h
  · rw [h, zero_mul] at ha; exact absurd ha (by decide)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))

private lemma c0_11_affine (v : ZMod 11 → ℕ) (a : (ZMod 11)ˣ) (b : ZMod 11) :
    c0_11 (fun r ↦ v (a.1 * r + b)) = c0_11 v := by
  unfold c0_11
  let e : ZMod 11 ≃ ZMod 11 := affineEquiv a b
  exact Fintype.sum_equiv e (fun r ↦ v (e r) * v (e r)) (fun y ↦ v y * v y) (fun _ ↦ rfl)

private lemma cs11_affine (v : ZMod 11 → ℕ) (a : (ZMod 11)ˣ) (b s : ZMod 11) :
    cs11 (fun r ↦ v (a.1 * r + b)) s = cs11 v (a.1 * s) := by
  unfold cs11
  let e : ZMod 11 ≃ ZMod 11 := affineEquiv a b
  refine Fintype.sum_equiv e _ (fun y ↦ v (y + a.1 * s) * v y) (fun r ↦ ?_)
  have harg : a.1 * (r + s) + b = e r + a.1 * s := by
    change a.1 * (r + s) + b = a.1 * r + b + a.1 * s
    ring
  dsimp only
  rw [harg]; rfl

private lemma sum_zmod11 (g : ZMod 11 → ℕ) :
    ∑ r : ZMod 11, g r =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 := by
  have hu : (Finset.univ : Finset (ZMod 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

private lemma c0_11_ge_and_odd {v : ZMod 11 → ℕ} (hsum : ∑ r : ZMod 11, v r = 11) :
    11 ≤ c0_11 v ∧ c0_11 v % 2 = 1 := by
  have hle : ∑ r : ZMod 11, v r ≤ c0_11 v :=
    Finset.sum_le_sum fun r _ ↦ Nat.le_mul_self (v r)
  have hpar : ∀ r : ZMod 11, (v r * v r) % 2 = v r % 2 := by
    intro r
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one (v r) with h | h <;> simp [h]
  have hm : (∑ r : ZMod 11, v r * v r) % 2 = (∑ r : ZMod 11, v r) % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod (s := Finset.univ) (f := v)]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ hpar r
  rw [hsum] at hle hm
  exact ⟨hle, by simpa [c0_11] using hm⟩

private lemma zmod11_normalize {v : ZMod 11 → ℕ} (hsum : ∑ r : ZMod 11, v r = 11)
    (hc0 : c0_11 v ≤ 31) :
    ∃ (a : (ZMod 11)ˣ) (b : ZMod 11),
      let u : ZMod 11 → ℕ := fun r ↦ v (a.1 * r + b)
      1 ≤ u 1 ∧ u 1 ≤ u 0 ∧ u 0 ≤ 5 ∧ (∀ r, u r ≤ u 0) ∧ (∀ r ≠ 0, u r ≤ u 1) ∧
        ∑ r : ZMod 11, u r = 11 ∧ c0_11 u = c0_11 v ∧
        ∀ s : ZMod 11, cs11 u s = cs11 v (a.1 * s) := by
  obtain ⟨r₀, -, hr₀⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  let v₁ : ZMod 11 → ℕ := fun r ↦ v (r + r₀)
  have hv₁_sum : ∑ r : ZMod 11, v₁ r = 11 := by
    simpa [v₁] using (Fintype.sum_equiv (Equiv.addRight r₀) v₁ v (fun _ ↦ rfl)).symm ▸ hsum
  have hv₁_c0 : c0_11 v₁ = c0_11 v := by
    simpa [v₁, c0_11] using c0_11_affine v 1 r₀
  have hv₁_le : ∀ r, v₁ r ≤ v₁ 0 := fun r ↦ by
    simpa [v₁] using hr₀ (r + r₀) (Finset.mem_univ _)
  have hv₁_lt11 : v₁ 0 < 11 := by
    by_contra h11
    have hge : 11 ≤ v₁ 0 := by omega
    have hsq : 121 ≤ v₁ 0 * v₁ 0 := Nat.mul_le_mul hge hge
    have hle_sum : v₁ 0 * v₁ 0 ≤ c0_11 v₁ :=
      Finset.single_le_sum (f := fun r ↦ v₁ r * v₁ r) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (0 : ZMod 11))
    omega
  have hsplit : v₁ 0 + ∑ r ∈ Finset.univ.erase 0, v₁ r = 11 := by
    rw [Finset.add_sum_erase Finset.univ v₁ (Finset.mem_univ (0 : ZMod 11)), hv₁_sum]
  have herase_pos : 0 < ∑ r ∈ Finset.univ.erase 0, v₁ r := by omega
  obtain ⟨r₁, hr₁_mem, hr₁_max⟩ := Finset.exists_max_image (Finset.univ.erase 0) v₁ ⟨1, by decide⟩
  have hr₁_ne : r₁ ≠ 0 := (Finset.mem_erase.mp hr₁_mem).1
  have hr₁_pos : 1 ≤ v₁ r₁ := by
    by_contra h0
    have hz : ∀ r ∈ Finset.univ.erase 0, v₁ r = 0 := by
      intro r hr
      have := hr₁_max r hr
      omega
    have hsum0 : ∑ r ∈ Finset.univ.erase 0, v₁ r = 0 := Finset.sum_eq_zero hz
    omega
  let a : (ZMod 11)ˣ := unitOfNeZero r₁ hr₁_ne
  have ha_val : a.1 = r₁ := unitOfNeZero_val r₁ hr₁_ne
  refine ⟨a, r₀, ?_⟩
  intro u
  have hu_eq : ∀ r, u r = v₁ (a.1 * r) := fun r ↦ rfl
  have hu1 : u 1 = v₁ r₁ := by simp [u, v₁, ha_val]
  have hu0 : u 0 = v₁ 0 := by simp [u, v₁]
  have hu0_sq : u 0 * u 0 ≤ c0_11 v := by
    rw [← hv₁_c0, hu0]
    exact Finset.single_le_sum (f := fun r ↦ v₁ r * v₁ r) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (0 : ZMod 11))
  have hu0_le5 : u 0 ≤ 5 := by
    by_contra h6
    have : 6 ≤ u 0 := by omega
    have : 36 ≤ u 0 * u 0 := Nat.mul_le_mul this this
    omega
  have hu_sum : ∑ r : ZMod 11, u r = 11 := by
    let e : ZMod 11 ≃ ZMod 11 := affineEquiv a r₀
    change ∑ r : ZMod 11, v (e r) = 11
    exact (Fintype.sum_equiv e (fun r ↦ v (e r)) v (fun _ ↦ rfl)).trans hsum
  refine ⟨hu1 ▸ hr₁_pos, hu1 ▸ hu0 ▸ hv₁_le r₁, hu0_le5, ?_, ?_, hu_sum, ?_, ?_⟩
  · intro r; rw [hu0, hu_eq]; exact hv₁_le (a.1 * r)
  · intro r hr
    rw [hu1, hu_eq]
    have har : a.1 * r ∈ Finset.univ.erase 0 :=
      Finset.mem_erase.mpr ⟨zmod11_unit_mul_ne_zero a hr, Finset.mem_univ _⟩
    exact hr₁_max (a.1 * r) har
  · exact c0_11_affine v a r₀
  · intro s; exact cs11_affine v a r₀ s

private lemma cs11_eval (v : ZMod 11 → ℕ) :
    c0_11 v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 + v 4 * v 4 + v 5 * v 5 +
      v 6 * v 6 + v 7 * v 7 + v 8 * v 8 + v 9 * v 9 + v 10 * v 10 ∧
    cs11 v 1 = v 0 * v 1 + v 1 * v 2 + v 2 * v 3 + v 3 * v 4 + v 4 * v 5 + v 5 * v 6 +
      v 6 * v 7 + v 7 * v 8 + v 8 * v 9 + v 9 * v 10 + v 10 * v 0 ∧
    cs11 v 2 = v 0 * v 2 + v 1 * v 3 + v 2 * v 4 + v 3 * v 5 + v 4 * v 6 + v 5 * v 7 +
      v 6 * v 8 + v 7 * v 9 + v 8 * v 10 + v 9 * v 0 + v 10 * v 1 ∧
    cs11 v 3 = v 0 * v 3 + v 1 * v 4 + v 2 * v 5 + v 3 * v 6 + v 4 * v 7 + v 5 * v 8 +
      v 6 * v 9 + v 7 * v 10 + v 8 * v 0 + v 9 * v 1 + v 10 * v 2 ∧
    cs11 v 4 = v 0 * v 4 + v 1 * v 5 + v 2 * v 6 + v 3 * v 7 + v 4 * v 8 + v 5 * v 9 +
      v 6 * v 10 + v 7 * v 0 + v 8 * v 1 + v 9 * v 2 + v 10 * v 3 ∧
    cs11 v 5 = v 0 * v 5 + v 1 * v 6 + v 2 * v 7 + v 3 * v 8 + v 4 * v 9 + v 5 * v 10 +
      v 6 * v 0 + v 7 * v 1 + v 8 * v 2 + v 9 * v 3 + v 10 * v 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold c0_11; rw [sum_zmod11]
  · unfold cs11; rw [sum_zmod11]; ring_nf
    rw [show (11 : ZMod 11) = 0 by decide]; ring
  · unfold cs11; rw [sum_zmod11]; ring_nf
    rw [show (11 : ZMod 11) = 0 by decide, show (12 : ZMod 11) = 1 by decide]; ring
  · unfold cs11; rw [sum_zmod11]; ring_nf
    rw [show (11 : ZMod 11) = 0 by decide, show (12 : ZMod 11) = 1 by decide,
      show (13 : ZMod 11) = 2 by decide]; ring
  · unfold cs11; rw [sum_zmod11]; ring_nf
    rw [show (11 : ZMod 11) = 0 by decide, show (12 : ZMod 11) = 1 by decide,
      show (13 : ZMod 11) = 2 by decide, show (14 : ZMod 11) = 3 by decide]; ring
  · unfold cs11; rw [sum_zmod11]; ring_nf
    rw [show (11 : ZMod 11) = 0 by decide, show (12 : ZMod 11) = 1 by decide,
      show (13 : ZMod 11) = 2 by decide, show (14 : ZMod 11) = 3 by decide,
      show (15 : ZMod 11) = 4 by decide]; ring

private lemma sqDiff10_eq_int (x : ℕ) :
    (sqDiff10 x : ℤ) = ((x : ℤ) - 10) ^ 2 := by
  unfold sqDiff10
  split_ifs with h
  · have : ((x - 10 : ℕ) : ℤ) = (x : ℤ) - 10 := by omega
    push_cast; rw [this]; ring
  · have : ((10 - x : ℕ) : ℤ) = 10 - (x : ℤ) := by omega
    push_cast; rw [this]; ring

private lemma sqDiff10_comp (x y : ℕ) (h : x + y = 20) : sqDiff10 x = sqDiff10 y := by
  zify
  rw [sqDiff10_eq_int, sqDiff10_eq_int]
  have hz : (x : ℤ) = 20 - (y : ℤ) := by omega
  rw [hz]; ring

private lemma checkV1Vec_spec {v : ZMod 11 → ℕ}
    (hsum : ∑ r : ZMod 11, v r = 11)
    (hc0_le : c0_11 v ≤ 21)
    (hc_le : ∀ s : ℕ, 1 ≤ s → s ≤ 5 → cs11 v (s : ZMod 11) ≤ 20)
    (hnorm : 1 ≤ v 1 ∧ v 1 ≤ v 0 ∧ v 0 ≤ 5 ∧ (∀ r, v r ≤ v 0) ∧ (∀ r ≠ 0, v r ≤ v 1)) :
    let var := sqDiff10 (cs11 v 1) + sqDiff10 (cs11 v 2) + sqDiff10 (cs11 v 3) +
      sqDiff10 (cs11 v 4) + sqDiff10 (cs11 v 5)
    let key := pack5 (cs11 v 1) (cs11 v 2) (cs11 v 3) (cs11 v 4) (cs11 v 5)
    (c0_11 v = 11 → var ≤ 5) ∧
    (c0_11 v = 13 → var ≤ 4) ∧
    (c0_11 v = 15 → var ≤ 15 ∧ tree15.mem key = true) ∧
    (c0_11 v = 17 → var ≤ 54 ∧ tree17.mem key = true) ∧
    (c0_11 v = 19 → var ≤ 117 ∧ tree19.mem key = true) ∧
    (c0_11 v = 21 → tree21.mem key = true) := by
  have hv0_le3 : v 0 ≤ 3 := by
    have hsq0 : v 0 * v 0 ≤ c0_11 v :=
      Finset.single_le_sum (f := fun r ↦ v r * v r) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    have h11 : 11 ≤ c0_11 v := (c0_11_ge_and_odd hsum).1
    have hv0_sq : v 0 * v 0 + (11 - v 0) ≤ c0_11 v := by
      have hs := hsum; rw [sum_zmod11] at hs
      have he := (cs11_eval v).1
      have h1 := Nat.le_mul_self (v 1); have h2 := Nat.le_mul_self (v 2)
      have h3 := Nat.le_mul_self (v 3); have h4 := Nat.le_mul_self (v 4)
      have h5 := Nat.le_mul_self (v 5); have h6 := Nat.le_mul_self (v 6)
      have h7 := Nat.le_mul_self (v 7); have h8 := Nat.le_mul_self (v 8)
      have h9 := Nat.le_mul_self (v 9); have h10 := Nat.le_mul_self (v 10)
      omega
    by_contra h4
    have : 4 ≤ v 0 := by omega
    have : 16 ≤ v 0 * v 0 := Nat.mul_le_mul this this
    omega
  have hchk_r : checkRange checkV1Vec 11 21 (v 0) (v 1) = true := by
    have hv0v1 : v 1 ≤ v 0 := hnorm.2.1
    interval_cases hv0 : v 0
    · omega
    · have : v 1 = 1 := by omega
      rw [this]; exact t_v1_m1
    · exact allLe_apply (by omega) t_v1_m2 (x := v 1) hv0v1
    · exact allLe_apply (by omega) t_v1_m3 (x := v 1) hv0v1
  have hsum' := hsum; rw [sum_zmod11] at hsum'
  have hc_odd := c0_11_ge_and_odd hsum
  have he := cs11_eval v
  have hvec := checkRange_sound checkV1Vec hnorm.1 hnorm.2.1 hnorm.2.2.1
    (hnorm.2.2.2.2 2 (by decide)) (hnorm.2.2.2.2 3 (by decide)) (hnorm.2.2.2.2 4 (by decide))
    (hnorm.2.2.2.2 5 (by decide)) (hnorm.2.2.2.2 6 (by decide)) (hnorm.2.2.2.2 7 (by decide))
    (hnorm.2.2.2.2 8 (by decide)) (hnorm.2.2.2.2 9 (by decide)) (hnorm.2.2.2.2 10 (by decide))
    hsum' (by rw [← he.1]; exact hc_odd.1) (by rw [← he.1]; exact hc0_le) hchk_r
  dsimp only [checkV1Vec] at hvec
  rw [← he.1, ← he.2.1, ← he.2.2.1, ← he.2.2.2.1, ← he.2.2.2.2.1, ← he.2.2.2.2.2] at hvec
  have h1 : cs11 v 1 ≤ 20 := by simpa using hc_le 1 (by decide) (by decide)
  have h2 : cs11 v 2 ≤ 20 := by simpa using hc_le 2 (by decide) (by decide)
  have h3 : cs11 v 3 ≤ 20 := by simpa using hc_le 3 (by decide) (by decide)
  have h4 : cs11 v 4 ≤ 20 := by simpa using hc_le 4 (by decide) (by decide)
  have h5 : cs11 v 5 ≤ 20 := by simpa using hc_le 5 (by decide) (by decide)
  simp only [show ¬(cs11 v 1 > 20) by omega, show ¬(cs11 v 2 > 20) by omega,
    show ¬(cs11 v 3 > 20) by omega, show ¬(cs11 v 4 > 20) by omega,
    show ¬(cs11 v 5 > 20) by omega, ↓reduceIte] at hvec
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    simp only [h, BEq.rfl, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      show (13 == 11) = false by decide, show (15 == 11) = false by decide,
      show (15 == 13) = false by decide, show (17 == 11) = false by decide,
      show (17 == 13) = false by decide, show (17 == 15) = false by decide,
      show (19 == 11) = false by decide, show (19 == 13) = false by decide,
      show (19 == 15) = false by decide, show (19 == 17) = false by decide,
      show (21 == 11) = false by decide, show (21 == 13) = false by decide,
      show (21 == 15) = false by decide, show (21 == 17) = false by decide,
      show (21 == 19) = false by decide, Bool.false_eq_true] at hvec
  · exact hvec
  · exact hvec
  · exact hvec
  · exact hvec
  · exact hvec
  · exact hvec

private lemma checkV2Vec_spec {v : ZMod 11 → ℕ}
    (hsum : ∑ r : ZMod 11, v r = 11)
    (hc0_lo : 21 ≤ c0_11 v) (hc0_hi : c0_11 v ≤ 31)
    (hc_le : ∀ s : ℕ, 1 ≤ s → s ≤ 5 → cs11 v (s : ZMod 11) ≤ 20)
    (hnorm : 1 ≤ v 1 ∧ v 1 ≤ v 0 ∧ v 0 ≤ 5 ∧ (∀ r, v r ≤ v 0) ∧ (∀ r ≠ 0, v r ≤ v 1)) :
    (c0_11 v = 21 ∧ cs11 v 1 = 10 ∧ cs11 v 2 = 10 ∧ cs11 v 3 = 10 ∧
      cs11 v 4 = 10 ∧ cs11 v 5 = 10 ∧
      isB1NormVec (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) = true) ∨
    (let var := sqDiff10 (cs11 v 1) + sqDiff10 (cs11 v 2) + sqDiff10 (cs11 v 3) +
      sqDiff10 (cs11 v 4) + sqDiff10 (cs11 v 5)
     let d1 := 20 - cs11 v 1; let d2 := 20 - cs11 v 2; let d3 := 20 - cs11 v 3
     let d4 := 20 - cs11 v 4; let d5 := 20 - cs11 v 5
     let noneIn (t : NatTree) : Prop :=
       t.mem (pack5 d1 d2 d3 d4 d5) = false ∧
       t.mem (pack5 d2 d4 d5 d3 d1) = false ∧
       t.mem (pack5 d3 d5 d2 d1 d4) = false ∧
       t.mem (pack5 d4 d3 d1 d5 d2) = false ∧
       t.mem (pack5 d5 d1 d4 d2 d3) = false
     (c0_11 v = 31 → var > 5) ∧
     (c0_11 v = 29 → var > 4) ∧
     (c0_11 v = 27 → var > 15 ∨ noneIn tree15) ∧
     (c0_11 v = 25 → var > 54 ∨ noneIn tree17) ∧
     (c0_11 v = 23 → var > 117 ∨ noneIn tree19) ∧
     (c0_11 v = 21 → noneIn tree21)) := by
  have hv0_ge2 : 2 ≤ v 0 := by
    by_contra h1
    have h0 : v 0 ≤ 1 := by omega
    have hle1 : ∀ r : ZMod 11, v r ≤ 1 := fun r ↦ (hnorm.2.2.2.1 r).trans h0
    have hsq1 : ∀ r : ZMod 11, v r * v r ≤ v r := fun r ↦ by have := hle1 r; nlinarith
    have hc11 : c0_11 v ≤ 11 := by
      calc
        c0_11 v = ∑ r : ZMod 11, v r * v r := rfl
        _ ≤ ∑ r : ZMod 11, v r := Finset.sum_le_sum fun r _ ↦ hsq1 r
        _ = 11 := hsum
    omega
  have hchk_r : checkRange checkV2Vec 21 31 (v 0) (v 1) = true := by
    have hv0v1 : v 1 ≤ v 0 := hnorm.2.1
    have hv05 : v 0 ≤ 5 := hnorm.2.2.1
    interval_cases hv0 : v 0
    · exact allLe_apply (by omega) t_v2_m2 (x := v 1) hv0v1
    · exact allLe_apply (by omega) t_v2_m3 (x := v 1) hv0v1
    · exact allLe_apply (by omega) t_v2_m4 (x := v 1) hv0v1
    · exact allLe_apply (by omega) t_v2_m5 (x := v 1) hv0v1
  have hsum' := hsum; rw [sum_zmod11] at hsum'
  have he := cs11_eval v
  have hvec := checkRange_sound checkV2Vec hnorm.1 hnorm.2.1 hnorm.2.2.1
    (hnorm.2.2.2.2 2 (by decide)) (hnorm.2.2.2.2 3 (by decide)) (hnorm.2.2.2.2 4 (by decide))
    (hnorm.2.2.2.2 5 (by decide)) (hnorm.2.2.2.2 6 (by decide)) (hnorm.2.2.2.2 7 (by decide))
    (hnorm.2.2.2.2 8 (by decide)) (hnorm.2.2.2.2 9 (by decide)) (hnorm.2.2.2.2 10 (by decide))
    hsum' (by rw [← he.1]; exact hc0_lo) (by rw [← he.1]; exact hc0_hi) hchk_r
  dsimp only [checkV2Vec] at hvec
  rw [← he.1, ← he.2.1, ← he.2.2.1, ← he.2.2.2.1, ← he.2.2.2.2.1, ← he.2.2.2.2.2] at hvec
  have h1 : cs11 v 1 ≤ 20 := by simpa using hc_le 1 (by decide) (by decide)
  have h2 : cs11 v 2 ≤ 20 := by simpa using hc_le 2 (by decide) (by decide)
  have h3 : cs11 v 3 ≤ 20 := by simpa using hc_le 3 (by decide) (by decide)
  have h4 : cs11 v 4 ≤ 20 := by simpa using hc_le 4 (by decide) (by decide)
  have h5 : cs11 v 5 ≤ 20 := by simpa using hc_le 5 (by decide) (by decide)
  simp only [show ¬(cs11 v 1 > 20) by omega, show ¬(cs11 v 2 > 20) by omega,
    show ¬(cs11 v 3 > 20) by omega, show ¬(cs11 v 4 > 20) by omega,
    show ¬(cs11 v 5 > 20) by omega, ↓reduceIte] at hvec
  by_cases hb1 : c0_11 v = 21 ∧ cs11 v 1 = 10 ∧ cs11 v 2 = 10 ∧ cs11 v 3 = 10 ∧
      cs11 v 4 = 10 ∧ cs11 v 5 = 10
  · left
    refine ⟨hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2.1, hb1.2.2.2.2.1, hb1.2.2.2.2.2, ?_⟩
    simp only [hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2.1, hb1.2.2.2.2.1, hb1.2.2.2.2.2,
      BEq.rfl, Bool.and_self, ↓reduceIte] at hvec
    exact hvec
  · right
    have hb_false : (c0_11 v == 21 && cs11 v 1 == 10 && cs11 v 2 == 10 &&
        cs11 v 3 == 10 && cs11 v 4 == 10 && cs11 v 5 == 10) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_contra hc
      push Not at hc
      exact hb1 ⟨hc.1.1.1.1.1, hc.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩
    simp only [hb_false, Bool.false_eq_true, ↓reduceIte] at hvec
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [h, BEq.rfl, ↓reduceIte, decide_eq_true_eq] at hvec; exact hvec
    · simp only [h, show (29 == 31) = false by decide, Bool.false_eq_true, BEq.rfl,
        ↓reduceIte, decide_eq_true_eq] at hvec
      exact hvec
    · simp only [h, show (27 == 31) = false by decide, show (27 == 29) = false by decide,
        Bool.false_eq_true, BEq.rfl, ↓reduceIte] at hvec
      by_cases hv : sqDiff10 (cs11 v 1) + sqDiff10 (cs11 v 2) + sqDiff10 (cs11 v 3) +
          sqDiff10 (cs11 v 4) + sqDiff10 (cs11 v 5) > 15
      · exact Or.inl hv
      · right
        simp only [hv, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hvec
        exact ⟨hvec.1.1.1.1, hvec.1.1.1.2, hvec.1.1.2, hvec.1.2, hvec.2⟩
    · simp only [h, show (25 == 31) = false by decide, show (25 == 29) = false by decide,
        show (25 == 27) = false by decide, Bool.false_eq_true, BEq.rfl, ↓reduceIte] at hvec
      by_cases hv : sqDiff10 (cs11 v 1) + sqDiff10 (cs11 v 2) + sqDiff10 (cs11 v 3) +
          sqDiff10 (cs11 v 4) + sqDiff10 (cs11 v 5) > 54
      · exact Or.inl hv
      · right
        simp only [hv, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hvec
        exact ⟨hvec.1.1.1.1, hvec.1.1.1.2, hvec.1.1.2, hvec.1.2, hvec.2⟩
    · simp only [h, show (23 == 31) = false by decide, show (23 == 29) = false by decide,
        show (23 == 27) = false by decide, show (23 == 25) = false by decide,
        Bool.false_eq_true, BEq.rfl, ↓reduceIte] at hvec
      by_cases hv : sqDiff10 (cs11 v 1) + sqDiff10 (cs11 v 2) + sqDiff10 (cs11 v 3) +
          sqDiff10 (cs11 v 4) + sqDiff10 (cs11 v 5) > 117
      · exact Or.inl hv
      · right
        simp only [hv, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hvec
        exact ⟨hvec.1.1.1.1, hvec.1.1.1.2, hvec.1.1.2, hvec.1.2, hvec.2⟩
    · simp only [h, show (21 == 31) = false by decide, show (21 == 29) = false by decide,
        show (21 == 27) = false by decide, show (21 == 25) = false by decide,
        show (21 == 23) = false by decide, Bool.false_eq_true, BEq.rfl, ↓reduceIte,
        Bool.and_eq_true, Bool.not_eq_true'] at hvec
      exact ⟨hvec.1.1.1.1, hvec.1.1.1.2, hvec.1.1.2, hvec.1.2, hvec.2⟩

/-- Quadratic-residue weight profile on `ZMod 11` (`1` at `0`, `2` on `{1, 3, 4, 5, 9}`). -/
def v1Base (r : ZMod 11) : ℕ :=
  match r.val with | 0 => 1 | 1 => 2 | 3 => 2 | 4 => 2 | 5 => 2 | 9 => 2 | _ => 0

/-- Quadratic-nonresidue weight profile on `ZMod 11` (`1` at `0`, `2` on `{2, 6, 7, 8, 10}`). -/
def v2Neg (r : ZMod 11) : ℕ :=
  match r.val with | 0 => 1 | 2 => 2 | 6 => 2 | 7 => 2 | 8 => 2 | 10 => 2 | _ => 0

lemma v2Neg_def (r : ZMod 11) :
    v2Neg r =
      match r.val with | 0 => 1 | 2 => 2 | 6 => 2 | 7 => 2 | 8 => 2 | 10 => 2 | _ => 0 := by
  unfold v2Neg; rfl

lemma v1Base_zero : v1Base 0 = 1 := by unfold v1Base; rfl

lemma v1Base_sum : ∑ r : ZMod 11, v1Base r = 11 := by
  rw [sum_zmod11]; decide

lemma v1Base_val :
    v1Base 0 = 1 ∧ v1Base 1 = 2 ∧ v1Base 2 = 0 ∧ v1Base 3 = 2 ∧
    v1Base 4 = 2 ∧ v1Base 5 = 2 ∧ v1Base 6 = 0 ∧ v1Base 7 = 0 ∧
    v1Base 8 = 0 ∧ v1Base 9 = 2 ∧ v1Base 10 = 0 := by
  decide

lemma v2Neg_neg_eq_v1Base (r : ZMod 11) : v2Neg (-r) = v1Base r := by
  fin_cases r <;> decide

private lemma v1Base_mul_unit (a : (ZMod 11)ˣ) :
    (∀ r, v1Base (a.1 * r) = v1Base r) ∨ (∀ r, v1Base (a.1 * r) = v2Neg r) := by
  rcases zmod11_unit_cases a with h | h | h | h | h | h | h | h | h | h
  · left; intro r; rw [h]; fin_cases r <;> decide
  · right; intro r; rw [h]; fin_cases r <;> decide
  · left; intro r; rw [h]; fin_cases r <;> decide
  · left; intro r; rw [h]; fin_cases r <;> decide
  · left; intro r; rw [h]; fin_cases r <;> decide
  · right; intro r; rw [h]; fin_cases r <;> decide
  · right; intro r; rw [h]; fin_cases r <;> decide
  · right; intro r; rw [h]; fin_cases r <;> decide
  · left; intro r; rw [h]; fin_cases r <;> decide
  · right; intro r; rw [h]; fin_cases r <;> decide

private lemma v2Neg_mul_unit (a : (ZMod 11)ˣ) :
    (∀ r, v2Neg (a.1 * r) = v2Neg r) ∨ (∀ r, v2Neg (a.1 * r) = v1Base r) := by
  rcases v1Base_mul_unit a with h | h
  · left
    intro r
    calc
      v2Neg (a.1 * r) = v1Base (-(a.1 * r)) := by rw [← v2Neg_neg_eq_v1Base, neg_neg]
      _ = v1Base (a.1 * (-r)) := by rw [mul_neg]
      _ = v1Base (-r) := h (-r)
      _ = v2Neg (-(-r)) := (v2Neg_neg_eq_v1Base (-r)).symm
      _ = v2Neg r := by rw [neg_neg]
  · right
    intro r
    calc
      v2Neg (a.1 * r) = v1Base (-(a.1 * r)) := by rw [← v2Neg_neg_eq_v1Base, neg_neg]
      _ = v1Base (a.1 * (-r)) := by rw [mul_neg]
      _ = v2Neg (-r) := h (-r)
      _ = v1Base r := v2Neg_neg_eq_v1Base r

private lemma isB1NormVec_to_shift {u : ZMod 11 → ℕ}
    (hb : isB1NormVec (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (u 9) (u 10) = true) :
    ∃ t : ZMod 11, (∀ r, u r = v1Base (r + t)) ∨ (∀ r, u r = v2Neg (r + t)) := by
  simp only [isB1NormVec, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    and_assoc, or_assoc] at hb
  rcases hb with ⟨hu0, hu1, (⟨h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ | ⟨h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ |
      ⟨h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ | ⟨h2,h3,h4,h5,h6,h7,h8,h9,h10⟩)⟩
  · refine ⟨4, Or.inl fun r ↦ ?_⟩
    rcases zmod11_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hu0]; decide
    · rw [hu1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
    · rw [h4]; decide
    · rw [h5]; decide
    · rw [h6]; decide
    · rw [h7]; decide
    · rw [h8]; decide
    · rw [h9]; decide
    · rw [h10]; decide
  · refine ⟨7, Or.inr fun r ↦ ?_⟩
    rcases zmod11_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hu0]; decide
    · rw [hu1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
    · rw [h4]; decide
    · rw [h5]; decide
    · rw [h6]; decide
    · rw [h7]; decide
    · rw [h8]; decide
    · rw [h9]; decide
    · rw [h10]; decide
  · refine ⟨3, Or.inl fun r ↦ ?_⟩
    rcases zmod11_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hu0]; decide
    · rw [hu1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
    · rw [h4]; decide
    · rw [h5]; decide
    · rw [h6]; decide
    · rw [h7]; decide
    · rw [h8]; decide
    · rw [h9]; decide
    · rw [h10]; decide
  · refine ⟨6, Or.inr fun r ↦ ?_⟩
    rcases zmod11_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hu0]; decide
    · rw [hu1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
    · rw [h4]; decide
    · rw [h5]; decide
    · rw [h6]; decide
    · rw [h7]; decide
    · rw [h8]; decide
    · rw [h9]; decide
    · rw [h10]; decide

private lemma affine_shift_of_base {f u : ZMod 11 → ℕ} {a : (ZMod 11)ˣ} {b : ZMod 11}
    (hu : ∀ r, u r = f (a.1 * r + b))
    (hs : ∃ t : ZMod 11, (∀ r, u r = v1Base (r + t)) ∨ (∀ r, u r = v2Neg (r + t))) :
    ∃ t : ZMod 11, (∀ r, f r = v1Base (r + t)) ∨ (∀ r, f r = v2Neg (r + t)) := by
  have hf_eq : ∀ r : ZMod 11, f r = u (a⁻¹.1 * (r - b)) := by
    intro r
    rw [hu]
    congr 1
    symm
    calc
      a.1 * (a⁻¹.1 * (r - b)) + b = (a.1 * a⁻¹.1) * (r - b) + b := by ring
      _ = r := by simp
  have harg_eq : ∀ r t : ZMod 11,
      a⁻¹.1 * (r - b) + t = a⁻¹.1 * (r + (a.1 * t - b)) := by
    intro r t
    calc
      a⁻¹.1 * (r - b) + t = a⁻¹.1 * (r - b) + (a⁻¹.1 * a.1) * t := by simp
      _ = a⁻¹.1 * (r + (a.1 * t - b)) := by ring
  rcases hs with ⟨t, h1 | h2⟩
  · rcases v1Base_mul_unit a⁻¹ with hm | hm
    · refine ⟨a.1 * t - b, Or.inl fun r ↦ ?_⟩
      rw [hf_eq r, h1, harg_eq r t, hm]
    · refine ⟨a.1 * t - b, Or.inr fun r ↦ ?_⟩
      rw [hf_eq r, h1, harg_eq r t, hm]
  · rcases v2Neg_mul_unit a⁻¹ with hm | hm
    · refine ⟨a.1 * t - b, Or.inr fun r ↦ ?_⟩
      rw [hf_eq r, h2, harg_eq r t, hm]
    · refine ⟨a.1 * t - b, Or.inl fun r ↦ ?_⟩
      rw [hf_eq r, h2, harg_eq r t, hm]

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · left; rfl
  · right; rfl

/-- Modulo-`11` autocorrelation classification for `(231, 11, 11, 1)` short-orbit relative
difference families: any pair of `11`-element multisets over `ZMod 11` whose autocorrelation sums
to `20 + 22 * δ_{s, 0}` must both be translates of `v1Base` or `v2Neg`. -/
theorem mod11_classification (f : Fin 2 → ZMod 11 → ℕ)
    (hsum : ∀ i : Fin 2, ∑ r : ZMod 11, f i r = 11)
    (hcorr : ∀ s : ZMod 11,
      ∑ i : Fin 2, cs11 (f i) s = 20 + if s = 0 then 22 else 0) :
    ∀ i : Fin 2, ∃ t : ZMod 11, (∀ r, f i r = v1Base (r + t)) ∨ (∀ r, f i r = v2Neg (r + t)) := by
  have hsum2 : ∀ g : Fin 2 → ℕ, ∑ i : Fin 2, g i = g 0 + g 1 := fun g ↦ by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have hc0_sum : c0_11 (f 0) + c0_11 (f 1) = 42 := by
    have h := hcorr 0
    simp only [hsum2, cs11_zero, ↓reduceIte] at h
    exact h
  have hle_sum : ∃ i₀ i₁ : Fin 2, i₀ ≠ i₁ ∧ c0_11 (f i₀) ≤ 21 ∧ 21 ≤ c0_11 (f i₁) := by
    by_cases h0 : c0_11 (f 0) ≤ 21
    · exact ⟨0, 1, by decide, h0, by omega⟩
    · exact ⟨1, 0, by decide, by omega, by omega⟩
  rcases hle_sum with ⟨i₀, i₁, hne_i, hc0_le21, hc0_ge21⟩
  have hsum_i : c0_11 (f i₀) + c0_11 (f i₁) = 42 := by
    rcases fin2_cases i₀ with rfl | rfl <;> rcases fin2_cases i₁ with rfl | rfl
    · exact absurd rfl hne_i
    · exact hc0_sum
    · omega
    · exact absurd rfl hne_i
  have hc0_ge11 : 11 ≤ c0_11 (f i₀) := (c0_11_ge_and_odd (hsum i₀)).1
  have hc0_le31 : c0_11 (f i₁) ≤ 31 := by omega
  have hc_corr : ∀ s : ZMod 11, s ≠ 0 → cs11 (f i₀) s + cs11 (f i₁) s = 20 := by
    intro s hs
    have h := hcorr s
    simp only [hsum2, hs, ↓reduceIte] at h
    rcases fin2_cases i₀ with rfl | rfl <;> rcases fin2_cases i₁ with rfl | rfl
    · exact absurd rfl hne_i
    · exact h
    · omega
    · exact absurd rfl hne_i
  obtain ⟨a₁, b₁, hnorm₁⟩ := zmod11_normalize (hsum i₁) hc0_le31
  let u₁ : ZMod 11 → ℕ := fun r ↦ f i₁ (a₁.1 * r + b₁)
  let f₀' : ZMod 11 → ℕ := fun r ↦ f i₀ (a₁.1 * r + b₁)
  have hf₀'_sum : ∑ r : ZMod 11, f₀' r = 11 := by
    let e : ZMod 11 ≃ ZMod 11 := affineEquiv a₁ b₁
    change ∑ r : ZMod 11, f i₀ (e r) = 11
    exact (Fintype.sum_equiv e (fun r ↦ f i₀ (e r)) (f i₀) (fun _ ↦ rfl)).trans (hsum i₀)
  have hf₀'_c0 : c0_11 f₀' = c0_11 (f i₀) := c0_11_affine (f i₀) a₁ b₁
  have hpair_corr : ∀ s : ZMod 11, s ≠ 0 → cs11 f₀' s + cs11 u₁ s = 20 := by
    intro s hs
    rw [cs11_affine (f i₀) a₁ b₁ s, hnorm₁.2.2.2.2.2.2.2 s]
    exact hc_corr (a₁.1 * s) (zmod11_unit_mul_ne_zero a₁ hs)
  have hu₁_le20 : ∀ s : ℕ, 1 ≤ s → s ≤ 5 → cs11 u₁ (s : ZMod 11) ≤ 20 := by
    intro s hs1 hs5
    have hsne : (s : ZMod 11) ≠ 0 := by interval_cases s <;> decide
    have := hpair_corr (s : ZMod 11) hsne
    omega
  obtain ⟨a₀, b₀, hnorm₀⟩ :=
    zmod11_normalize hf₀'_sum (by rw [hf₀'_c0]; exact hc0_le21.trans (by decide))
  let u₀ : ZMod 11 → ℕ := fun r ↦ f₀' (a₀.1 * r + b₀)
  have hu₀_le20 : ∀ s : ℕ, 1 ≤ s → s ≤ 5 → cs11 u₀ (s : ZMod 11) ≤ 20 := by
    intro s hs1 hs5
    have hsne : (s : ZMod 11) ≠ 0 := by interval_cases s <;> decide
    rw [hnorm₀.2.2.2.2.2.2.2 s]
    have hmul : a₀.1 * (s : ZMod 11) ≠ 0 := zmod11_unit_mul_ne_zero a₀ hsne
    have hpc := hc_corr (a₁.1 * (a₀.1 * (s : ZMod 11))) (zmod11_unit_mul_ne_zero a₁ hmul)
    rw [← cs11_affine (f i₀) a₁ b₁ (a₀.1 * (s : ZMod 11))] at hpc
    change cs11 f₀' (a₀.1 * (s : ZMod 11)) + _ = 20 at hpc
    omega
  have hu0_sum : ∑ r : ZMod 11, u₀ r = 11 := hnorm₀.2.2.2.2.2.1
  have hu0_c0 : c0_11 u₀ = c0_11 (f i₀) := hnorm₀.2.2.2.2.2.2.1.trans hf₀'_c0
  have hu1_sum : ∑ r : ZMod 11, u₁ r = 11 := hnorm₁.2.2.2.2.2.1
  have hu1_c0 : c0_11 u₁ = c0_11 (f i₁) := hnorm₁.2.2.2.2.2.2.1
  have hv1_spec := checkV1Vec_spec hu0_sum (by rw [hu0_c0]; exact hc0_le21) hu₀_le20
    ⟨hnorm₀.1, hnorm₀.2.1, hnorm₀.2.2.1, hnorm₀.2.2.2.1, hnorm₀.2.2.2.2.1⟩
  have hv2_spec := checkV2Vec_spec hu1_sum (by rw [hu1_c0]; exact hc0_ge21)
    (by rw [hu1_c0]; exact hc0_le31) hu₁_le20
    ⟨hnorm₁.1, hnorm₁.2.1, hnorm₁.2.2.1, hnorm₁.2.2.2.1, hnorm₁.2.2.2.2.1⟩
  rcases hv2_spec with hb1 | hcontra
  · have hu₁_shift : ∃ t, (∀ r, u₁ r = v1Base (r + t)) ∨ (∀ r, u₁ r = v2Neg (r + t)) :=
      isB1NormVec_to_shift hb1.2.2.2.2.2.2
    have h0_21 : c0_11 u₀ = 21 := by rw [hu0_c0]; have := hb1.1; rw [hu1_c0] at this; omega
    have h0_10 : ∀ s : ZMod 11, s ≠ 0 → cs11 f₀' s = 10 := by
      intro s hs
      have hp := hpair_corr s hs
      have hu1_10 : cs11 u₁ s = 10 := by
        rcases zmod11_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hs
        · exact hb1.2.1
        · exact hb1.2.2.1
        · exact hb1.2.2.2.1
        · exact hb1.2.2.2.2.1
        · exact hb1.2.2.2.2.2.1
        · rw [show (6 : ZMod 11) = -5 by decide, cs11_neg]; exact hb1.2.2.2.2.2.1
        · rw [show (7 : ZMod 11) = -4 by decide, cs11_neg]; exact hb1.2.2.2.2.1
        · rw [show (8 : ZMod 11) = -3 by decide, cs11_neg]; exact hb1.2.2.2.1
        · rw [show (9 : ZMod 11) = -2 by decide, cs11_neg]; exact hb1.2.2.1
        · rw [show (10 : ZMod 11) = -1 by decide, cs11_neg]; exact hb1.2.1
      omega
    have hu₀_10 : cs11 u₀ 1 = 10 ∧ cs11 u₀ 2 = 10 ∧ cs11 u₀ 3 = 10 ∧
        cs11 u₀ 4 = 10 ∧ cs11 u₀ 5 = 10 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hnorm₀.2.2.2.2.2.2.2 _] <;>
        exact h0_10 _ (zmod11_unit_mul_ne_zero a₀ (by decide))
    have hu₀_b1 : isB1NormVec (u₀ 0) (u₀ 1) (u₀ 2) (u₀ 3) (u₀ 4) (u₀ 5)
        (u₀ 6) (u₀ 7) (u₀ 8) (u₀ 9) (u₀ 10) = true := by
      have hchk := checkV2Vec_spec hu0_sum (by omega) (by omega) hu₀_le20
        ⟨hnorm₀.1, hnorm₀.2.1, hnorm₀.2.2.1, hnorm₀.2.2.2.1, hnorm₀.2.2.2.2.1⟩
      rcases hchk with hb0 | hc0
      · exact hb0.2.2.2.2.2.2
      · exfalso
        have hmem := hv1_spec.2.2.2.2.2 h0_21
        have hnon := hc0.2.2.2.2.2 h0_21
        rw [hu₀_10.1, hu₀_10.2.1, hu₀_10.2.2.1, hu₀_10.2.2.2.1, hu₀_10.2.2.2.2] at hmem hnon
        simp only [Nat.reduceSub] at hnon
        exact absurd hmem (by rw [hnon.1]; decide)
    have hu₀_shift := isB1NormVec_to_shift hu₀_b1
    have hf₀'_shift := affine_shift_of_base (f := f₀') (u := u₀) (fun _ ↦ rfl) hu₀_shift
    have hfi₀_shift := affine_shift_of_base (f := f i₀) (u := f₀') (fun _ ↦ rfl) hf₀'_shift
    have hfi₁_shift := affine_shift_of_base (f := f i₁) (u := u₁) (fun _ ↦ rfl) hu₁_shift
    intro i
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases i₀ with rfl | rfl <;>
      rcases fin2_cases i₁ with rfl | rfl <;>
      first | exact absurd rfl hne_i | exact hfi₀_shift | exact hfi₁_shift
  · exfalso
    have h1e : cs11 f₀' 1 + cs11 u₁ 1 = 20 := hpair_corr 1 (by decide)
    have h2e : cs11 f₀' 2 + cs11 u₁ 2 = 20 := hpair_corr 2 (by decide)
    have h3e : cs11 f₀' 3 + cs11 u₁ 3 = 20 := hpair_corr 3 (by decide)
    have h4e : cs11 f₀' 4 + cs11 u₁ 4 = 20 := hpair_corr 4 (by decide)
    have h5e : cs11 f₀' 5 + cs11 u₁ 5 = 20 := hpair_corr 5 (by decide)
    have hvar_eq : sqDiff10 (cs11 u₁ 1) + sqDiff10 (cs11 u₁ 2) + sqDiff10 (cs11 u₁ 3) +
        sqDiff10 (cs11 u₁ 4) + sqDiff10 (cs11 u₁ 5) =
        sqDiff10 (cs11 u₀ 1) + sqDiff10 (cs11 u₀ 2) + sqDiff10 (cs11 u₀ 3) +
        sqDiff10 (cs11 u₀ 4) + sqDiff10 (cs11 u₀ 5) := by
      have hsq_u1 : sqDiff10 (cs11 u₁ 1) + sqDiff10 (cs11 u₁ 2) + sqDiff10 (cs11 u₁ 3) +
          sqDiff10 (cs11 u₁ 4) + sqDiff10 (cs11 u₁ 5) =
          sqDiff10 (cs11 f₀' 1) + sqDiff10 (cs11 f₀' 2) + sqDiff10 (cs11 f₀' 3) +
          sqDiff10 (cs11 f₀' 4) + sqDiff10 (cs11 f₀' 5) := by
        rw [sqDiff10_comp (cs11 u₁ 1) (cs11 f₀' 1) (by omega),
            sqDiff10_comp (cs11 u₁ 2) (cs11 f₀' 2) (by omega),
            sqDiff10_comp (cs11 u₁ 3) (cs11 f₀' 3) (by omega),
            sqDiff10_comp (cs11 u₁ 4) (cs11 f₀' 4) (by omega),
            sqDiff10_comp (cs11 u₁ 5) (cs11 f₀' 5) (by omega)]
      rw [hsq_u1]
      have hu_eq : ∀ s : ZMod 11, cs11 u₀ s = cs11 f₀' (a₀.1 * s) :=
        fun s ↦ hnorm₀.2.2.2.2.2.2.2 s
      rw [hu_eq 1, hu_eq 2, hu_eq 3, hu_eq 4, hu_eq 5]
      rcases zmod11_unit_cases a₀ with h | h | h | h | h | h | h | h | h | h <;> rw [h]
      · simp
      · have h2 : (2 * 3 : ZMod 11) = -5 := by decide
        have h3 : (2 * 4 : ZMod 11) = -3 := by decide
        have h4 : (2 * 5 : ZMod 11) = -1 := by decide
        simp only [mul_one, show (2 * 2 : ZMod 11) = 4 by decide, h2, h3, h4, cs11_neg]
        ring
      · have h2 : (3 * 2 : ZMod 11) = -5 := by decide
        have h3 : (3 * 3 : ZMod 11) = -2 := by decide
        have h4 : (3 * 4 : ZMod 11) = 1 := by decide
        have h5 : (3 * 5 : ZMod 11) = 4 := by decide
        simp only [mul_one, h2, h3, h4, h5, cs11_neg]
        ring
      · have h2 : (4 * 2 : ZMod 11) = -3 := by decide
        have h3 : (4 * 3 : ZMod 11) = 1 := by decide
        have h4 : (4 * 4 : ZMod 11) = 5 := by decide
        have h5 : (4 * 5 : ZMod 11) = -2 := by decide
        simp only [mul_one, h2, h3, h4, h5, cs11_neg]
        ring
      · have h2 : (5 * 2 : ZMod 11) = -1 := by decide
        have h3 : (5 * 3 : ZMod 11) = 4 := by decide
        have h4 : (5 * 4 : ZMod 11) = -2 := by decide
        have h5 : (5 * 5 : ZMod 11) = 3 := by decide
        simp only [mul_one, h2, h3, h4, h5, cs11_neg]
        ring
      · have h1 : (6 * 1 : ZMod 11) = -5 := by decide
        have h2 : (6 * 2 : ZMod 11) = 1 := by decide
        have h3 : (6 * 3 : ZMod 11) = -4 := by decide
        have h4 : (6 * 4 : ZMod 11) = 2 := by decide
        have h5 : (6 * 5 : ZMod 11) = -3 := by decide
        simp only [h1, h2, h3, h4, h5, cs11_neg]
        ring
      · have h1 : (7 * 1 : ZMod 11) = -4 := by decide
        have h2 : (7 * 2 : ZMod 11) = 3 := by decide
        have h3 : (7 * 3 : ZMod 11) = -1 := by decide
        have h4 : (7 * 4 : ZMod 11) = -5 := by decide
        have h5 : (7 * 5 : ZMod 11) = 2 := by decide
        simp only [h1, h2, h3, h4, h5, cs11_neg]
        ring
      · have h1 : (8 * 1 : ZMod 11) = -3 := by decide
        have h2 : (8 * 2 : ZMod 11) = 5 := by decide
        have h3 : (8 * 3 : ZMod 11) = 2 := by decide
        have h4 : (8 * 4 : ZMod 11) = -1 := by decide
        have h5 : (8 * 5 : ZMod 11) = -4 := by decide
        simp only [h1, h2, h3, h4, h5, cs11_neg]
        ring
      · have h1 : (9 * 1 : ZMod 11) = -2 := by decide
        have h2 : (9 * 2 : ZMod 11) = -4 := by decide
        have h3 : (9 * 3 : ZMod 11) = 5 := by decide
        have h4 : (9 * 4 : ZMod 11) = 3 := by decide
        have h5 : (9 * 5 : ZMod 11) = 1 := by decide
        simp only [h1, h2, h3, h4, h5, cs11_neg]
        ring
      · have h1 : (10 * 1 : ZMod 11) = -1 := by decide
        have h2 : (10 * 2 : ZMod 11) = -2 := by decide
        have h3 : (10 * 3 : ZMod 11) = -3 := by decide
        have h4 : (10 * 4 : ZMod 11) = -4 := by decide
        have h5 : (10 * 5 : ZMod 11) = -5 := by decide
        simp only [h1, h2, h3, h4, h5, cs11_neg]
    have hc0_sum' : c0_11 u₀ + c0_11 u₁ = 42 := by
      rw [hu0_c0, hu1_c0]; exact hsum_i
    have hc0_odd0 : c0_11 u₀ % 2 = 1 := (c0_11_ge_and_odd hu0_sum).2
    have hc0_odd1 : c0_11 u₁ % 2 = 1 := (c0_11_ge_and_odd hu1_sum).2
    have hc0_ge11' : 11 ≤ c0_11 u₀ := (c0_11_ge_and_odd hu0_sum).1
    have hc0_le21' : c0_11 u₀ ≤ 21 := by rw [hu0_c0]; exact hc0_le21
    have hc0_u0_cases : c0_11 u₀ = 11 ∨ c0_11 u₀ = 13 ∨ c0_11 u₀ = 15 ∨
        c0_11 u₀ = 17 ∨ c0_11 u₀ = 19 ∨ c0_11 u₀ = 21 := by omega
    have hmatch_tree : ∀ (t : NatTree),
        (t.mem (pack5 (20 - cs11 u₁ 1) (20 - cs11 u₁ 2) (20 - cs11 u₁ 3)
          (20 - cs11 u₁ 4) (20 - cs11 u₁ 5)) = false ∧
         t.mem (pack5 (20 - cs11 u₁ 2) (20 - cs11 u₁ 4) (20 - cs11 u₁ 5)
          (20 - cs11 u₁ 3) (20 - cs11 u₁ 1)) = false ∧
         t.mem (pack5 (20 - cs11 u₁ 3) (20 - cs11 u₁ 5) (20 - cs11 u₁ 2)
          (20 - cs11 u₁ 1) (20 - cs11 u₁ 4)) = false ∧
         t.mem (pack5 (20 - cs11 u₁ 4) (20 - cs11 u₁ 3) (20 - cs11 u₁ 1)
          (20 - cs11 u₁ 5) (20 - cs11 u₁ 2)) = false ∧
         t.mem (pack5 (20 - cs11 u₁ 5) (20 - cs11 u₁ 1) (20 - cs11 u₁ 4)
          (20 - cs11 u₁ 2) (20 - cs11 u₁ 3)) = false) →
        t.mem (pack5 (cs11 u₀ 1) (cs11 u₀ 2) (cs11 u₀ 3) (cs11 u₀ 4) (cs11 u₀ 5)) = true →
        False := by
      intro t hnone hmem
      have he1 : 20 - cs11 u₁ 1 = cs11 f₀' 1 := by omega
      have he2 : 20 - cs11 u₁ 2 = cs11 f₀' 2 := by omega
      have he3 : 20 - cs11 u₁ 3 = cs11 f₀' 3 := by omega
      have he4 : 20 - cs11 u₁ 4 = cs11 f₀' 4 := by omega
      have he5 : 20 - cs11 u₁ 5 = cs11 f₀' 5 := by omega
      have hu_eq : ∀ s : ZMod 11, cs11 u₀ s = cs11 f₀' (a₀.1 * s) :=
        fun s ↦ hnorm₀.2.2.2.2.2.2.2 s
      rw [he1, he2, he3, he4, he5] at hnone
      rw [hu_eq 1, hu_eq 2, hu_eq 3, hu_eq 4, hu_eq 5] at hmem
      rcases zmod11_unit_cases a₀ with h | h | h | h | h | h | h | h | h | h
      · rw [h, one_mul, one_mul, one_mul, one_mul, one_mul] at hmem
        rw [hnone.1] at hmem; cases hmem
      · rw [h, mul_one, show (2 * 2 : ZMod 11) = 4 by decide,
          show (2 * 3 : ZMod 11) = -5 by decide, show (2 * 4 : ZMod 11) = -3 by decide,
          show (2 * 5 : ZMod 11) = -1 by decide, cs11_neg, cs11_neg, cs11_neg] at hmem
        rw [hnone.2.1] at hmem; cases hmem
      · rw [h, mul_one, show (3 * 2 : ZMod 11) = -5 by decide,
          show (3 * 3 : ZMod 11) = -2 by decide, show (3 * 4 : ZMod 11) = 1 by decide,
          show (3 * 5 : ZMod 11) = 4 by decide, cs11_neg, cs11_neg] at hmem
        rw [hnone.2.2.1] at hmem; cases hmem
      · rw [h, mul_one, show (4 * 2 : ZMod 11) = -3 by decide,
          show (4 * 3 : ZMod 11) = 1 by decide, show (4 * 4 : ZMod 11) = 5 by decide,
          show (4 * 5 : ZMod 11) = -2 by decide, cs11_neg, cs11_neg] at hmem
        rw [hnone.2.2.2.1] at hmem; cases hmem
      · rw [h, mul_one, show (5 * 2 : ZMod 11) = -1 by decide,
          show (5 * 3 : ZMod 11) = 4 by decide, show (5 * 4 : ZMod 11) = -2 by decide,
          show (5 * 5 : ZMod 11) = 3 by decide, cs11_neg, cs11_neg] at hmem
        rw [hnone.2.2.2.2] at hmem; cases hmem
      · rw [h, mul_one, show (6 * 2 : ZMod 11) = 1 by decide,
          show (6 * 3 : ZMod 11) = -4 by decide, show (6 * 4 : ZMod 11) = 2 by decide,
          show (6 * 5 : ZMod 11) = -3 by decide, show (6 : ZMod 11) = -5 by decide,
          cs11_neg, cs11_neg, cs11_neg] at hmem
        rw [hnone.2.2.2.2] at hmem; cases hmem
      · rw [h, mul_one, show (7 * 2 : ZMod 11) = 3 by decide,
          show (7 * 3 : ZMod 11) = -1 by decide, show (7 * 4 : ZMod 11) = -5 by decide,
          show (7 * 5 : ZMod 11) = 2 by decide, show (7 : ZMod 11) = -4 by decide,
          cs11_neg, cs11_neg, cs11_neg] at hmem
        rw [hnone.2.2.2.1] at hmem; cases hmem
      · rw [h, mul_one, show (8 * 2 : ZMod 11) = 5 by decide,
          show (8 * 3 : ZMod 11) = 2 by decide, show (8 * 4 : ZMod 11) = -1 by decide,
          show (8 * 5 : ZMod 11) = -4 by decide, show (8 : ZMod 11) = -3 by decide,
          cs11_neg, cs11_neg, cs11_neg] at hmem
        rw [hnone.2.2.1] at hmem; cases hmem
      · rw [h, mul_one, show (9 * 2 : ZMod 11) = -4 by decide,
          show (9 * 3 : ZMod 11) = 5 by decide, show (9 * 4 : ZMod 11) = 3 by decide,
          show (9 * 5 : ZMod 11) = 1 by decide, show (9 : ZMod 11) = -2 by decide,
          cs11_neg, cs11_neg] at hmem
        rw [hnone.2.1] at hmem; cases hmem
      · rw [h, mul_one, show (10 * 2 : ZMod 11) = -2 by decide,
          show (10 * 3 : ZMod 11) = -3 by decide, show (10 * 4 : ZMod 11) = -4 by decide,
          show (10 * 5 : ZMod 11) = -5 by decide, show (10 : ZMod 11) = -1 by decide,
          cs11_neg, cs11_neg, cs11_neg, cs11_neg, cs11_neg] at hmem
        rw [hnone.1] at hmem; cases hmem
    rcases hc0_u0_cases with h | h | h | h | h | h
    · have := hv1_spec.1 h; have := hcontra.1 (by omega); omega
    · have := hv1_spec.2.1 h; have := hcontra.2.1 (by omega); omega
    · obtain ⟨hv, hm⟩ := hv1_spec.2.2.1 h
      rcases hcontra.2.2.1 (by omega) with hv' | hnone
      · omega
      · exact hmatch_tree tree15 hnone hm
    · obtain ⟨hv, hm⟩ := hv1_spec.2.2.2.1 h
      rcases hcontra.2.2.2.1 (by omega) with hv' | hnone
      · omega
      · exact hmatch_tree tree17 hnone hm
    · obtain ⟨hv, hm⟩ := hv1_spec.2.2.2.2.1 h
      rcases hcontra.2.2.2.2.1 (by omega) with hv' | hnone
      · omega
      · exact hmatch_tree tree19 hnone hm
    · exact hmatch_tree tree21 (hcontra.2.2.2.2.2 (by omega)) (hv1_spec.2.2.2.2.2 h)


end ShortOrbit231Mod11

end Papers.arxiv_2401_08274
