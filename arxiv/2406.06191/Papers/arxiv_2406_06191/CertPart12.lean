module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On the
   unique solvability of the simultaneous Pell equations $x^2-ay^2 = 1$ and $z^2-bx^2 = 1$",
   arXiv:2406.06191 (v1), https://arxiv.org/abs/2406.06191v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_06191.CertDefs

/-!
# Algorithm 1 Kernel-Checked Certificate Part 12 (`2178 ≤ b ≤ 2433`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`2178 ≤ b ≤ 2433`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_034 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2178 (packHex 0 [
                0x80000000000007,
                0x14619654ab46081caf239521e4224016937900d6a31a75b0,
                0x9cadc009ff0042000aa20c08004f6e6fbb56988dff200002,
                0x8030400097cf9884ecdaac52808400042adc01d058c341a2]))
              (.leaf 2179 0x9c5d21cb7bb7b4b72))
            (.node
              (.leaf 2180 (packHex 0 [
                0xa0000000000001,
                0x49f0ca4984af321049e4dee1a81c681088690125645d86e3,
                0xebf4c32dca00568010c60c0c0057f2d29881dac3fac80008,
                0x80406001243891a8a2cf578fc10500021fc4cef91dfd92b2]))
              (.leaf 2181 0x2000431fdccd5f3ca9b6e)))
          (.node
            (.node
              (.leaf 2182 0x347de66d84c224a46)
              (.leaf 2183 (packHex 0 [
                0x30000000000005ba2ff21950dfb5fcd74,
                0x6e112e173812c40480424babd27e75f88e1afac01400024,
                0xd85020011911cdd9b939a4f58103000294c6c30a23b3d8a2])))
            (.node
              (.leaf 2184 (packHex 0 [
                0x6000000000000841a3,
                0xded6dd7cb370c7dbdff11e15a010a74480a0000000000000,
                0x128f83dde771eb93b10d620cc0a2002f9d0e1020a5e7326,
                0x792701b3cb80260004410a0c01ad03af831f7aa3d3c00003,
                0x83080b8ae700ce5e267721d8106000329f50b140fb0e68e]))
              (.leaf 2185 (packHex 0 [
                0x800000000000000264117f4e,
                0x973dd09e7800832027e00b97638100046f0057a77a111bd6])))))
        (.node
          (.node
            (.node
              (.leaf 2186 (packHex 0 [
                0x1000000000002a03fa36d3ab8,
                0xb1ac83cd9d590418dc2159ce48200061e1ef159e7102a7a]))
              (.leaf 2187 (packHex 0 [
                0x1000000000000000208842,
                0x31d4f53246d89230238009848301003a5e8bbad8ec10cafa])))
            (.node
              (.leaf 2188 0x100659df0d1a92d1b1b5e)
              (.leaf 2189 (packHex 0 [
                0x18000000000000243475eaeca,
                0xc2190de106b87007b604bd76403000613a7b022ad8be950]))))
          (.node
            (.node
              (.leaf 2190 (packHex 0 [
                0x80000000000001,
                0xc6b0def0de3fc6d440c353a1d0205014821900c31bf5ffb2,
                0x9069a09003f0009e40c08001040379f5af7ef4b700002,
                0x6030400098dfabdfdb5ca12bc08400042776fbbe2d63a0da]))
              (.leaf 2191 (packHex 0 [
                0x800000000000037ebda29fa0,
                0x839d5adf11748890a2c0787bc40100033956d330341e7b7a])))
            (.node
              (.leaf 2192 (packHex 0 [
                0x4faed14e2112bccec770c02780072,
                0xa860200027f936c142843ebc8102000310045d7d9d047c62]))
              (.leaf 2193 (packHex 0 [
                0x20,
                0x4dd06add588ad0e540004362010013bd359ef930388356]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2194 0x24ea87ce12bc5a24e)
              (.leaf 2195 (packHex 0 [
                0x200000,
                0x69ba00f3dfd08dc17225505e04980142f07020,
                0x100881beadc72fbe8c00006a1820003c236c2129e452662])))
            (.node
              (.leaf 2196 (packHex 0 [
                0x200000,
                0x2d63adc8cc044fd0f89b1b1713417dc13a2508020,
                0x297504312d3a486aec0001a6182000393b6196ce18edf3a]))
              (.leaf 2197 0x3000267c4aab2ebb2b9ce)))
          (.node
            (.node
              (.leaf 2198 (packHex 0 [
                0x200000,
                0x53cb1360e0474f821765f06a055c01a17c7020,
                0x86d5d2d38e090358c00007818200039a68d9b6522f7024]))
              (.leaf 2199 (packHex 0 [
                0x10077a,
                0x277c54e53c3230a007a000bfc28100031dcd0849c0c7267e])))
            (.node
              (.leaf 2200 (packHex 0 [
                0x200000,
                0x1267c26d3cbd97caec7d4f06004b40150487020,
                0x171ce67c62bd41bfb400006c182000293fd7ba74e63af80]))
              (.leaf 2201 (packHex 0 [
                0x8000000000006d61250952db,
                0x8284e67d043e8b90f7e0f2cc44810004f31b49caef9f5a14])))))
        (.node
          (.node
            (.node
              (.leaf 2202 (packHex 0 [
                0x200000,
                0x146473bf73e3a65d8aa176c30e00f6c097b708020,
                0x37e94a55fdde0ee54000124182002541e09c6bb80e3b74]))
              (.leaf 2203 0x57ce1ca647cf407b6))
            (.node
              (.leaf 2204 (packHex 0 [
                0x400000,
                0xc08527e413eec9ed84044109408a803a0dc7040,
                0x9e749cf9fb86c5c600000b4185000864dedc7154bc3972]))
              (.leaf 2205 (packHex 0 [
                0x18000000000008c84d02f2acb5ce7bd,
                0xa440b1634c4a7852677922400000000000000167ae826fbe,
                0x82a10d1593c076001c108c1c026d4da9147b1ebb29380004,
                0xc440e00e41e0f3bfaca21864408c00067e393e3eadd56a9e]))))
          (.node
            (.node
              (.leaf 2206 0x3a7b83b84f2b25364)
              (.leaf 2207 (packHex 0 [
                0x140000000000003c2b965ebfc05b464e72157c,
                0x3983fe0283652021d904489612404fdd16f00be002737181,
                0x800de70e9c5f5ce97537000131880c0019590982ea76539d,
                0xe8206000a188ef0df008f15f8085000e52203fa88fad8e74])))
            (.node
              (.leaf 2208 (packHex 0 [
                0x140000000000,
                0xda7125f7dbbb1d9a500c6dd162f83fe83fda29224000000,
                0x18d78726529a7064d846073c31833801c166204000,
                0x114bac873d716b2ce476e4833029800c5ae38,
                0x73ad53769dcb53782a47a010a002b7a30601e217eca341f4,
                0x672d64006a0009902860015117f5fb9370fe3cc00010d103,
                0xa55d1d20db222ca2900001d8614000a0f259ae0ed3167,
                0xf820c000b1c328f979257bb7408a0004a9adeb03413c28ea]))
              (.leaf 2209 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2210 (packHex 0 [
                0xa000000000002a50c8,
                0xc31f8752cd15cfbba0917c1ff41ff2049100000000000000,
                0x263e7ea2577c48e1d004c60cc0a60031710e1801284d450,
                0x80778124e4801a8002640a18007607b703d55624c9580000,
                0xec30c001d1ca22ba52f42d01c08a00025e4101e02e669448]))
              (.leaf 2211 (packHex 0 [
                0xa000000000000338f7350693edebd8,
                0xa00a0a61cc1ff8142161010000000000000000db24b3a1d2,
                0x32a3af3cbac05f0013a00c0c00f0cc745ee8c17ea9380009,
                0x904060026a0f1ae274d5af65c105000921407701815e0a8e])))
            (.node
              (.leaf 2212 (packHex 0 [
                0x1010c7,
                0xe6e85ca2f0a46840078000ba62810003f2bea546d0578dec]))
              (.leaf 2213 (packHex 0 [
                0xc00000,
                0x8d4069eb9a84b1b8bb2e1b4f71a8254c2953a090e0,
                0xd2fa085373dcb542e000026420c00086b7edfd45b9b0e30]))))
          (.node
            (.node
              (.leaf 2214 (packHex 0 [
                0x800000000000000343acb255,
                0x6f9cf78ade56833028c00c02c3810002d8c873038a457f6a]))
              (.leaf 2215 (packHex 0 [
                0x11ec2b,
                0x5b209d38b2215ca0108002a8c3010021aafda339f7d28f9a])))
            (.node
              (.leaf 2216 (packHex 0 [
                0x40,
                0x541d0e16f31ec1c2800055a203000808b9ce2adf904b84]))
              (.leaf 2217 (packHex 0 [
                0x1154db,
                0x2c33f809e403916010c002bc2301000626a82f0014772e04])))))
        (.node
          (.node
            (.node
              (.leaf 2218 (packHex 0 [
                0x100000000000001e9a97a4c79,
                0x49ca8f7379dc85d05ea030cdc402000e83211566671475e4]))
              (.leaf 2219 (packHex 0 [
                0x200000,
                0x1882521247ec8e71db5c9d7e91501af81815688020,
                0x13b5093534a18f1e0c0001d2202007e3f70163f1791d614])))
            (.node
              (.leaf 2220 (packHex 0 [
                0x80000000000000004152ccc5491ce7d56f35a02880078,
                0x9460600613b9bbbd75bfbea9c10500041ddad058689a9a5e]))
              (.leaf 2221 0x1000f30c672dca8646024)))
          (.node
            (.node
              (.leaf 2222 (packHex 0 [
                0x80000000000000,
                0x5643a5dfae9c71c935a6f3214813c8090ca0e0c0b438386b,
                0x78b320e3b802b80055a0a0800897d081ee6dac5c3f00001,
                0x94304003f4290784ba5e53b940840006166c28eccb8dd460]))
              (.leaf 2223 (packHex 0 [
                0x40000000000b9cd23ebccafb8920e1a82,
                0x617f23237684feb009060000000000000016ee06b1864856,
                0xe32396de0c809f002e1c8e08009342368603abc78cf80006,
                0xa44040009e49c0f97b659dce00840002df084b1a9f3f052c])))
            (.node
              (.leaf 2224 (packHex 0 [
                0x8000000000000010002edf9d,
                0x25b77a28988583f036a0138263810004466bcf479cad4b66]))
              (.leaf 2225 (packHex 0 [
                0x30000000000000d6767be5414ecc7c83d,
                0x853f0d60e60087238804007554fe45683189e76400e80015,
                0x9c5040028a7b5214a3d1f02841030002ffcc09b7becc2e72]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2226 (packHex 0 [
                0x200000,
                0x12d606374aca6ccdf9942f06e05ac01ca507020,
                0x17ea98e7e15d878a6c00007e1820002bce32973b0e7dae4]))
              (.leaf 2227 (packHex 0 [
                0x800000000000018a6785b1a6,
                0x4ffaf8bc359f8610648035fd440100027c98da72809049ce])))
            (.node
              (.leaf 2228 (packHex 0 [
                0x10000000000000e0ce17c489cedf690,
                0xda8060a2502d4023ec710180000000000000007d4d54c394,
                0x4335cb17a6c051000f0c8c1400ca01a4b0426afeaaf80003,
                0x2430a0027f007b2b5ee72e68c089001a6088e95a27324546]))
              (.leaf 2229 0x20002a0d903d88d1e3072)))
          (.node
            (.node
              (.leaf 2230 (packHex 0 [
                0x800000000001a60bde1f516bfb66a3,
                0x362b09e4006100800b6120c00000000000000243c765b2e6,
                0xf400cfa915c09000270a8c08003f9d695499672b41200005,
                0xf04040010aa92de62717d18ac0840002c25e36e7abd77e74]))
              (.leaf 2231 (packHex 0 [
                0x200000,
                0xf759b778538c748051c4f909608d003bd207020,
                0x165d9d83f3ebe0ecc80000b81820003562869de64e1d0a4])))
            (.node
              (.leaf 2232 (packHex 0 [
                0x80000000000000,
                0x137bbdf160fe55273d8c13a120109006bc50e0c0338e46bb,
                0x4d7279330680260004498a08006d6cca20b4832292e80001,
                0x5c3040021f6bc3aedf2b9e4e8084000231af84834d7b9430]))
              (.leaf 2233 (packHex 0 [
                0x80000000000000,
                0x2c544e251aaea16bcb2cbc214c1440096b40e0c0650bbf96,
                0x2d58cc2a16802c8005838a080017242e8594775077e00001,
                0x9c30400737bd926b8ea8504fc08400094080977d61321ada])))))
        (.node
          (.node
            (.node
              (.leaf 2234 0x1000262257eeaea5e9c3c)
              (.leaf 2235 (packHex 0 [
                0x300000000000024dd6c1f115dd60bdaaa,
                0x1c230ec10740a9370804015e026b2f46e6b2297000fc0019,
                0x1c502000dd20060df8bc42f781030002b3bc6152739bbb08])))
            (.node
              (.leaf 2236 (packHex 0 [
                0x200000,
                0x9f6bfab4eb798a6e74799470d60e740883548020,
                0xc51ceba9e8bb88b5c0001141820004eb1d11369d24692c]))
              (.leaf 2237 0x3001aff86287f1b06c1d2)))
          (.node
            (.node
              (.leaf 2238 (packHex 0 [
                0x600000000000001d3e6514b549442,
                0x6bbb30ca14013100882b0e08008b5316ffb2666a7220000d,
                0xac40400093f9abb3ac25d4794103000fba123411da043280]))
              (.leaf 2239 0x2112a2b3b06675ba0))
            (.node
              (.leaf 2240 (packHex 0 [
                0xa0000000000d7d60d5,
                0x136563442d6e793684b2ac48d07e0208a100000000000000,
                0x1bfd645c0bcebddbf10d1d614c1410094268e1817dfe9b07,
                0x58fcf9f1b2002c0005710a1400f587533e10698697000001,
                0x9830a006a5a59e37b06b9ed5408a0013de95ab8493354cfc]))
              (.leaf 2241 (packHex 0 [
                0x52d8d2d1e225aa47bb1cc02d0008f,
                0x606020003cf881f780773c5681020002d0df0578e4289b68])))))))

/-- Kernel-checked Algorithm 1 certificate for `2178 ≤ b ≤ 2241`. -/
theorem certChunk_034_ok : ∃ node : CertNode, verifyNode node 2178 2241 = true :=
  ⟨certChunk_034, by decide⟩

private def certChunk_035 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2242 (packHex 0 [
                0x800000000000001d23e22f33,
                0x316fb2a8b02083b032601118c3810002bf174e73f4e0f050]))
              (.leaf 2243 (packHex 0 [
                0x200000,
                0x1682fe0b21fa948b9ef9c4dd718a21bc22f1909020,
                0x151273cbe5fe6325b4000232202000268d4fdb0d1e0fb7c])))
            (.node
              (.leaf 2244 (packHex 0 [
                0x300000000000006c5f26c4249ad4173f4,
                0x8beb0da0ec408d18c8040145aa9e654b072723f400ec0016,
                0x3c504003208c0fa6032cc196c103000336e9881d7c82fc4c]))
              (.leaf 2245 (packHex 0 [
                0x180000000000000040ff01ac8,
                0xe88e8c088c2183502b800d5be3830003c31c2a23da6a189a]))))
          (.node
            (.node
              (.leaf 2246 (packHex 0 [
                0x800000000004a273fed735c4,
                0xd35d420b235b8e614fa192396481000a4877439e60650d16]))
              (.leaf 2247 (packHex 0 [
                0x80000000000003,
                0x7100c4f6b29a455d249af661d820e815211100c7ad8d5de2,
                0x765950a58e0040000a1a8c08004d63771a5652d478980002,
                0x68304000609ead17ddb15d5cc0840007df8250be8f9c9e06])))
            (.node
              (.leaf 2248 (packHex 0 [
                0x200000,
                0x100662ade69f420cd2a208d0aa0a5c04e4407020,
                0x11b9598fd60dfed4e80000d218200021974af41728a350e]))
              (.leaf 2249 (packHex 0 [
                0x40,
                0x1b3b7943be4e9881f00005cc2030009d707046baebb8f16])))))
        (.node
          (.node
            (.node
              (.leaf 2250 (packHex 0 [
                0x200000,
                0xab1e37ff729cd90fb84750660534018d387020,
                0x3f1685d50ce229812c0000761820002c0e06cbb19272854]))
              (.leaf 2251 (packHex 0 [
                0x6000000000000018b10641ef3b4cd,
                0xbae9a7961140fb00625e8e08002c5d83e3c9121d0ce0000b,
                0x4040013b790dcda070318b4083000a6eacbd4dbe3e6872])))
            (.node
              (.leaf 2252 (packHex 0 [
                0x400000,
                0x2b6f6b8d98b254f2c5c18e4ecf1ee2e3c3b18209040,
                0xc5851a981836965740002da2040005d2196d84675842d0]))
              (.leaf 2253 (packHex 0 [
                0x18000000000014d265e1fb86c,
                0x5b72a67a5c678c2108210ddb0483001d0dd714e5ea9b3dba]))))
          (.node
            (.node
              (.leaf 2254 (packHex 0 [
                0x10f1a6,
                0xbc577e2b492223c012a003480301000333dd57d90d5b19d6]))
              (.leaf 2255 (packHex 0 [
                0x140000000000,
                0x46ecb9d0abe685f3b0ca593ac52068305ae022020000000,
                0x552fd91676127c5d43023811a004b3c181804343,
                0xe18e810ba37fa10001f2080c00df34c285448feb73880000,
                0xcc306001aaa20a9646aab3ea408500083dcee270baaa4d9e])))
            (.node
              (.leaf 2256 (packHex 0 [
                0x12000000000012cb2760861e147,
                0xc0ce043ce0e3d45b387396a92200000000000008678f4307,
                0x45b53688c59dd4c3983fe028367203800000000000001979,
                0xf44b3e1b1a5b1274f983602ca00dfd638634e75d92fe8748,
                0x786eda00fa0026ee305000f1107f14e353ff4d8000362102,
                0x802ef4020640c87cbd2700004b0614003c33add3dd80275b,
                0xa820a00028425fe6870a7ef3c0890006e371893deed317de]))
              (.leaf 2257 0x10005f94479d77c542562)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2258 (packHex 0 [
                0x400000,
                0x122e3a7b6278f67a62e975ee71501b0418267c8040,
                0x13ce98c43f8a3f4ae40001d22040002ea80a6a0fd484382]))
              (.leaf 2259 (packHex 0 [
                0x300000000000c308437936cd8ece9e048,
                0x4cb91f82f8c3debc8904386a0c62a7683d9f6c8002000051,
                0x84602000b1a3175c1a5096ec8103001acd0bec6f621aeff2])))
            (.node
              (.leaf 2260 (packHex 0 [
                0x20000000000000001ee485,
                0x98fb70fdc804d7501c00066f43020002077d0e3f033b3672]))
              (.leaf 2261 (packHex 0 [
                0x600000000000185c57,
                0x20c90cc68ac04de7c991741f101e793090a0000000000000,
                0xa06822ae14853d9d6350e60fc0db804eb40e1025b6f74cf,
                0x9fb80e29c4803080065a0a0c001e6be541994576fdc80004,
                0x18406008f660363b6630e2d4c1060006915b24b925a315ee]))))
          (.node
            (.node
              (.leaf 2262 (packHex 0 [
                0x6000000000000000ef57433e52d17,
                0x428787660d40ac00348f0e0805a0c5f25b9a4c7f6a780007,
                0x404040017415de626acc413040830002271d142411015a00]))
              (.leaf 2263 (packHex 0 [
                0x6000000000000002842ca10be8edc,
                0x2b459e4e0e00ba003bc58e080005aab8858086557f580007,
                0xe440400093ad9d8b4686603c8083000261aefcfd5e9ca724])))
            (.node
              (.leaf 2264 (packHex 0 [
                0x200000,
                0x153fe182adccb7849b2cb5f084076802cb947020,
                0x4d50c7d2943a1826400009e182000270c9fee7827c328c]))
              (.leaf 2265 (packHex 0 [
                0x10048f,
                0xa9ea40d9e124d760072000aae281000219212aeb87c8bdb8])))))
        (.node
          (.node
            (.node
              (.leaf 2266 (packHex 0 [
                0x8000000000000676a940d1d0,
                0xb7ba6585ef8890a1c0771f24010008d22ff78678b2951e]))
              (.leaf 2267 (packHex 0 [
                0x110876,
                0x1a46d5bf9c0bb5800d6001e4e28100022ee6fe66bcbcb2d0])))
            (.node
              (.leaf 2268 (packHex 0 [
                0x8940d0f5e91bf28b5eeb402c4008b,
                0xc60600515cc80fee8da686bc105000273c6eccfde8b8414]))
              (.leaf 2269 0x10002157766f561b14282)))
          (.node
            (.node
              (.leaf 2270 (packHex 0 [
                0x20,
                0x6946f0329fba03ef00003f2201000865f78ccc6dd88cf6]))
              (.leaf 2271 (packHex 0 [
                0x10165d,
                0xeb7fd7ae6294a8800a20012fc2810002c132797d19e9ee4e])))
            (.node
              (.leaf 2272 (packHex 0 [
                0x100000000000016899ff2694b0d22ea998ae7a2e03d,
                0x683bc4c921c0000000000000724a0d8b8e35740490a52dc2,
                0x9027a01224b1c3000000000000000104123d2af112af8be5,
                0x2080cc002c0f1828025062baa925e1c7d9300420006af142,
                0x84764b97915713dcb000081881000189ec45969a52823,
                0x58208002ef1102892219f6d58088000450f955ea08f3896c]))
              (.leaf 2273 (packHex 0 [
                0x1000000000000085e4f0de347,
                0xcfa8679ddc2187207d004d9d440200120e9295d1bc47924a])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2274 (packHex 0 [
                0x20,
                0x5bc8b28783f8164dc0003ce2010002610377258616f7d0]))
              (.leaf 2275 (packHex 0 [
                0x600000000004fd3c69,
                0x91c91caad3f358d1d8723c38d853644090a0000000000000,
                0x7dd67577e7a2be8ba61fd8a16816b00b6140e11a95ab0223,
                0xfa7fe55ad28048800c6c0c0c000d78f9cf2f6ba669b80006,
                0xc8406004329f061cc004f61341060005d0960dd89793cb7e])))
            (.node
              (.leaf 2276 (packHex 0 [
                0x10000000000008ac4afb3e652,
                0xcd7dbc9581f38b10e7c0d90b8482000cb80d9d4a546a2ae0]))
              (.leaf 2277 (packHex 0 [
                0x600000,
                0x6746e6525a211368418b036716c1e401d23b49060,
                0x43f0ae0c57189e9fc400020020600043bea53e1c939d776]))))
          (.node
            (.node
              (.leaf 2278 (packHex 0 [
                0x40000000000000002cda1cb31bfb44e1596d6038400cf,
                0x706020002e200910400fb0ae41020009dccebb89f188c51e]))
              (.leaf 2279 (packHex 0 [
                0x20,
                0x46f8f33136644aa3500007ae2010002ad1445eabbc75dc4])))
            (.node
              (.leaf 2280 (packHex 0 [
                0x1,
                0x28177ec5ee058d41aeb1b86d064046190813f,
                0x1121c00000000000035ae730cc5de5eae0d451d5c3683b60,
                0x23a02203000000000000000237a1a23795022d631e4f8121,
                0x4e8f182820361326c083c83135d0058000ad3142002861,
                0x53d13dde32b5b10000be8810002d8d791c8ba77eed980000,
                0xd03080029574441bb2ca7277c0880007139dc1a603012ef6]))
              (.leaf 2281 0x9a9316bb5cc72feb0))))
        (.node
          (.node
            (.node
              (.leaf 2282 (packHex 0 [
                0x3000000000012d8733f17b8a2905a0415,
                0x4a311f22eb03c0ee09042d4ad443f3cf9a04c10c01fc004f,
                0xd46020001f28d141b18c9f60c103000339083c7fb19519da]))
              (.leaf 2283 (packHex 0 [
                0x200000,
                0x5e649eb16793937a35db8707e06e00279a47020,
                0x28e6420caed6ef38400009418200083cdd7748d229dfda])))
            (.node
              (.leaf 2284 0x10004efe506611b60ff88)
              (.leaf 2285 (packHex 0 [
                0x681871,
                0x26a85599483d5880148003d7a3080008660e50507c7c16d0]))))
          (.node
            (.node
              (.leaf 2286 (packHex 0 [
                0x6000000000000009d49438d856c95,
                0xe042cbde0f00cc8045fb8e080040eb1e89f2b68cf1780008,
                0xc44040032c2779c3d493f64900830004c48033c2460b30ae]))
              (.leaf 2287 0x27349254abd060a92))
            (.node
              (.leaf 2288 (packHex 0 [
                0xe000000000003c8095f6c890af6ca2e0f40c229434802e0,
                0xa0901800000000000001a0fa6f7ad759b4633c849c2101d7,
                0xb1451c2b68964669d436f8a47b700840015541820016ac,
                0x300b70da0a05670001488810003f6d089a933d448d180001,
                0x3c308002abd47047863fbf1400870003d3289214900a7786]))
              (.leaf 2289 (packHex 0 [
                0x3000000000005f4ce799a411620a500fa,
                0x44931c6290c3078d49045f936ff7c89c9cee6f8c01d00045,
                0x305020031d2ac5797da2c5cd8103000a9144bf00131adeee]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2290 (packHex 0 [
                0x1000000000000000d78b93803,
                0xbfe39057884983502ac00cff238200024d73615bc97d173e]))
              (.leaf 2291 (packHex 0 [
                0x17e9ed,
                0xff10c6e5e63bcf20142003b1c3010002dcaf4499095e2c02])))
            (.node
              (.leaf 2292 (packHex 0 [
                0xe000000000009d672725aecc86fa02bd9001e3704ea05a3,
                0xe01218000000000000093f7b27c45b0676359cf49c2a829a,
                0x13b9c1c2a65b3b9eaec0b96fc7e100b000227e182001240,
                0x62476d9bebf79c0001e28810006340abecce12fe0fe80001,
                0xa43080011af6eaabfcf4d795c107000222fb94d6f9a4c082]))
              (.leaf 2293 0x1000e97f9d7cc2fd2ebce)))
          (.node
            (.node
              (.leaf 2294 (packHex 0 [
                0x3000000000009fb559121c63396c6f761,
                0xf49b1e02c74375ed49041f92f9b4203e0981995801ec004b,
                0x986020008c0ab7c92df24247c1030002634ac899289801a6]))
              (.leaf 2295 (packHex 0 [
                0x80000000000004,
                0x9e3e5e9b36d857ef168b221b41d70118d8900c2f4aff26b,
                0x7d8ecb131b803a8008c88a08000eb4067f21074369f00002,
                0x3030400100ad03b712d5ae3f80840004571994257ef6102a])))
            (.node
              (.leaf 2296 (packHex 0 [
                0x70000000000ac4fd7c8,
                0xd12ff1a82f79727ff72944570746ab090c0000000000002e,
                0x6248395afb039d277a86261e021e81639390140000000000,
                0x38c10ecd13a3190c3f1c6c0848021f00c100a89d3c81,
                0x1f84c50ad0002000033d0a0c0006b64dc672afaa76480002,
                0x78306001209a6c290d315f05410700188449509b8194ee1e]))
              (.leaf 2297 0x100034666d6dc5c78b2a4))))
        (.node
          (.node
            (.node
              (.leaf 2298 (packHex 0 [
                0x6000000000000c365e,
                0x50f81302f6055cf350713417f413c4c080a0000000000000,
                0x2090ffad61e4a81d20a9ce0d80b08036d98e10106dbf8c0,
                0xe611c62dd500288004c18a1000d2778069bdbb881ef80003,
                0x4c30600223aeda754c9bef9bc106007a35a5ef09b06f82d6]))
              (.leaf 2299 (packHex 0 [
                0x4000000000000000924acbbaac113375ec00e03ec00f8,
                0x9460200017cd724e2c15b54401020002527c762bf8953732])))
            (.node
              (.leaf 2300 (packHex 0 [
                0xc00000000000c57c15,
                0x441c6ab7d34601a8c671b627002c82f09140000000000000,
                0x140421ef6e9cfc8f77b18de120109006bdf8e2031283029f,
                0x1286d8592a803800082b8a1c002fb97292cae1ce90300004,
                0xf040e0020b2c6a403b4a4918c10c000779be93beefb70b02]))
              (.leaf 2301 (packHex 0 [
                0x6000000000016b9c3d,
                0x9df7f987a750655d50923037184f290490a0000000000000,
                0x1c47b35dae58e3a3aa2960616416180ae4a8e115190bba78,
                0xe096ef78f78047000bfd8c0c005ed81dc559b84d88000006,
                0x984060010c8fe172e850af06c106000692540c7e4b83544e]))))
          (.node
            (.node
              (.leaf 2302 (packHex 0 [
                0x140000,
                0x48d59f2ada58cc4098c1b1f43b042502ad5c2020,
                0xb82827d907f3cc05477380c4002931181,
                0x804fe7556e161e299a9900013c880c00969fca7b3ca00454,
                0x68206000129b512811f4f20440850005842d62ba6d4826cc]))
              (.leaf 2303 (packHex 0 [
                0x140000000000,
                0x1be56a12f450cc075a4eb285ce30c4260440419224000000,
                0x271bc58ebf518353e0b5d07c32835401db5b204000,
                0x3f92ba4956e7582b1318ff83402ac00cfa238,
                0x7366b97f4b19b565082360112002d5830600959c67b1cb4c,
                0x8f06fa006e0009e62860018e71cd59f10d6ded4000114102,
                0x8002b59aa960a7bfcb3e00001e061801af08f6f35faaa65a,
                0x7820c001a2e54f05a501d8a5408a000242bc02306643928a])))
            (.node
              (.leaf 2304 0)
              (.leaf 2305 (packHex 0 [
                0xa0000000000042b5ce,
                0x3210b77e3a713894ae718621302207189100000000000000,
                0xe2f774fe3a1fe0da5449a0d40ab0033ee8e1801dc95a6a,
                0xafd841a4c9801b80027a0a18008af917d52fcdfb30e00000,
                0xf030c000e93cf2adc1716e68408a0006978da3c50093412c])))))))

/-- Kernel-checked Algorithm 1 certificate for `2242 ≤ b ≤ 2305`. -/
theorem certChunk_035_ok : ∃ node : CertNode, verifyNode node 2242 2305 = true :=
  ⟨certChunk_035, by decide⟩

private def certChunk_036 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2306 (packHex 0 [
                0xa0000000000003,
                0x73b5b380bced0453782f95e1dc2130157139011258ee6d57,
                0xede384ff4c006200149d0c0c0082e9e8ca87ac050ff80009,
                0xe84060001153809dc0cf4d0dc10500030ae959ac1c94c120]))
              (.leaf 2307 (packHex 0 [
                0x600000000001edc569,
                0xc9863ee47d7566982b3230372c4f550c90a0000000000000,
                0x8b5830ef90c9e416f8037d216416200ae980e10d108fa43f,
                0x1b53f152a78047000c018c0c012859ca8885e3c5ffd00006,
                0x9840600067893b38101d635541060002e16f4375f88a2296])))
            (.node
              (.leaf 2308 (packHex 0 [
                0xc00000000000c0601f,
                0xc7b1325c33391a43f691b627102ca3f89140000000000000,
                0x2a1ca03c02abf71992ae0ce120109806c1f8e207c8a2f2df,
                0x89debc14f7003800082f0a1c00c258622fd6022133800004,
                0xf440e0027542aa5817b2854d010c0007cef565bc38f7c386]))
              (.leaf 2309 0x400027e44d2dcd4b5cfe8)))
          (.node
            (.node
              (.leaf 2310 (packHex 0 [
                0x6000000000000d12fb,
                0xb57d3dada97f1218615136180413dac480a0000000000000,
                0x1e25836fcd88b5432af81e0d80b100370a8e1009cb32f6f,
                0xe1cbf928080288004c48a0c009af14abec91df52f480003,
                0x4c3060024e7f596cf54771ff8106000f39ad304386f0b766]))
              (.leaf 2311 0x2b7ffa35b9cd302ec))
            (.node
              (.leaf 2312 (packHex 0 [
                0xc0000000000004e,
                0xa16155f6d81749b232f5e1e42208165a390140000000000,
                0x7d262564392df20d8549c0848022188c100c6ce4599,
                0x1b68aae0f980200003400a0c00d888226d1c7584a6c00002,
                0x78308004c2502f834fbccf1501060002341ba52325a542dc]))
              (.leaf 2313 (packHex 0 [
                0x300000000000001a4158256cdaf70c7ca,
                0x3bd50da0ec808d5748040104d914d89d7e840f4400ec0016,
                0x385020006b3ed6c3f3db63df410300034c2543b72fb6dab0])))))
        (.node
          (.node
            (.node
              (.leaf 2314 0x10003fb6877e28e33fff2)
              (.leaf 2315 (packHex 0 [
                0x200000,
                0x29b6e47bcd771c6d1e3beb09208640371e07020,
                0x4cc39446c79cbc9740000b01820009b5d09581b7143a7e])))
            (.node
              (.leaf 2316 (packHex 0 [
                0xe00000000001ed2,
                0x1f77422901a6899760f7a63744f205b2fe92180000000000,
                0xbe0a20207a5f2e7d19e77ac2a829e013e5c1c28000000,
                0x8b5949c7029316d3480b80b10022bb182000db7,
                0xa85e81ca0b33720001e508100065f55ec148441ffe100001,
                0xa4308002c72dd187870c4478410700a5a9c70448d1a0405a]))
              (.leaf 2317 0x20003abba9d81d3e16972)))
          (.node
            (.node
              (.leaf 2318 (packHex 0 [
                0x300000000000b65fa59c343209d5b3163,
                0x7bd91b0266c2b6e2490413381371f8e195eee26801bc0040,
                0x4450200028859787b7da4745c10300026679cbab13136656]))
              (.leaf 2319 (packHex 0 [
                0x800000000000000ec94a5cc6,
                0x4e8be7713b3e83e035a012f1838100036465d98d3c9f5926])))
            (.node
              (.leaf 2320 (packHex 0 [
                0xe000000000001ff,
                0xda4da2824f406f91c9bdde29834f02eaee10180000000000,
                0x37497c1eb1ffe46810817ec2101db00b3561c28000000,
                0x12eca8fc00c708e314eef8085001587182000ee4,
                0x3202dc368698e700014a881000b0dc8953e0ab56e0580001,
                0x3c3080019f38f0b6262fe7b9808700035158359eb56425ea]))
              (.leaf 2321 (packHex 0 [
                0x80000000000b346a00b9eede,
                0x8c72df4126ac9181b862783e44810026b127e8f4f5cc10ce]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2322 (packHex 0 [
                0x200000,
                0x34763e3182d8831f01788f07806700237307020,
                0x9b769a178bc11218c00008c182006d91321f066380ccd4]))
              (.leaf 2323 (packHex 0 [
                0x20,
                0x11159d57a4e6507e78400044c2010002cd57966b5a532d18])))
            (.node
              (.leaf 2324 (packHex 0 [
                0x20,
                0x2bb57eed2822e3508000073620100021a94806933b8296c]))
              (.leaf 2325 (packHex 0 [
                0x80000000000000,
                0x63e33db809cee3397cc42ea17017300bcdd8e0c1ab5e7bea,
                0xe430384fd080310006850a08003165c3b5336f54e8a80001,
                0xcc304002fe6ce4cfa8787a5200840002fa82b243fa3087f4]))))
          (.node
            (.node
              (.leaf 2326 0x413366fbc2d7e611e)
              (.leaf 2327 (packHex 0 [
                0x4e4ff398b7d8c6e55368002e00093,
                0xf4602000a057a9f5695d76d1c102000375a05312f3c71bc6])))
            (.node
              (.leaf 2328 (packHex 0 [
                0x1,
                0x35d26751e7e8050a86a8fb22ee40c6300846d,
                0x2921c000000000000b5c27b4cd341b5b9643193d43703c20,
                0x2460220300000000000000031082455de177b0a898818124,
                0x4fef1828512289e8afe82ad976a0058000afa14200513d,
                0x92577e4478fb520000c08810005e1261942df21f0cd00000,
                0xd430800032df777dd251c75b408800034104d3a2199e3cec]))
              (.leaf 2329 (packHex 0 [
                0x100000000000000021aceb,
                0x14ca56a230a1e550218008a4630100281982aa1742d6c84e])))))
        (.node
          (.node
            (.node
              (.leaf 2330 (packHex 0 [
                0x400000,
                0x5333669bcdc30293abc95d0820720029f1c7040,
                0x11eff68b814b12bdbc00009818500024637d7073075d926]))
              (.leaf 2331 (packHex 0 [
                0x30000000000002da59377551c2641d63a,
                0xedf110c13a40e33788040279a34919c49c549c7c011c001e,
                0x7c5020008e68d2b081448906c10300022a9f591a370e8916])))
            (.node
              (.leaf 2332 (packHex 0 [
                0x5081d530fe275dd08870802cc008d,
                0xc602001d66c54278bddf7b3c10200054ca87a194a9c16b8]))
              (.leaf 2333 0x30007aad9ff13644f5012)))
          (.node
            (.node
              (.leaf 2334 (packHex 0 [
                0x200000,
                0x12f1ddabd7764a535ca36aa310a13700df3548020,
                0x325d6f25d92288dd4000162182000226a09fadd80bbade]))
              (.leaf 2335 (packHex 0 [
                0x5000000000001defd9,
                0x3f72b8ba759b5839ec316c1e3c1d20fc9080000000000000,
                0x9e15e62a8248e76aab3be0c809e802dd68e0c02fec15d0,
                0xd93272448b801a0002410a0c002ed45e93dab695de300000,
                0xe0306000415b128c119c1874c085000e157e7706a862afb6])))
            (.node
              (.leaf 2336 (packHex 0 [
                0x10000000000006bdf03783c650a9a6f2fd7a1e2ec3e,
                0xa03dbcc921c000000000000062e0a600233ffd8a4673bfc2,
                0x98284012a781c300000000000000009033f9d6d71f029bdf,
                0xdd80cf002d17182817e4bb1138800ba9be400420006cf142,
                0x80774404cdde14ee534b0000838810007ea6fad3b74f0248,
                0x7820800125b703eb59aae2dc0088000254a1d3cf810ed0d4]))
              (.leaf 2337 (packHex 0 [
                0x200000,
                0x43ec047be697323d5e9a7bc90e8101c0a35648020,
                0xb3440d40ff5e3836400012e18200032e7edc184b146dc6])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2338 (packHex 0 [
                0x30000000000001513007a1ca828566178,
                0x63d10f211240b51ec80401d57c8e11482ade7d740104001a,
                0x34504002cba3c7653c76c04c010300078a45de23addefcb6]))
              (.leaf 2339 0x5a331f225fc6df714))
            (.node
              (.leaf 2340 (packHex 0 [
                0x80000000000013,
                0x6c6dd38a2706dfe6a14b14228c33e82d2fd900e9d54ba73c,
                0xabd1540ddc005a0011d68c0800c8156793a2242b5e380003,
                0x84304001350ce7a31571baf200840005f4f1cdbff31e15b2]))
              (.leaf 2341 0x1000cc39e1e80318c05b8)))
          (.node
            (.node
              (.leaf 2342 (packHex 0 [
                0x100000000000000010f871,
                0xb6dbabdbbf086301900055343010002b6a113b513f5790a]))
              (.leaf 2343 (packHex 0 [
                0x80000000000000,
                0x3187c2e75c379302e4572ce15414d809e318e0c2420719ee,
                0x90f69421dc802d0005b48a0800c2af87ef14c56e3f980001,
                0xa43040007dfc70aa85baa80a408400096c8ff2360059d5f2])))
            (.node
              (.leaf 2344 (packHex 0 [
                0x1000000000000b49594e8a784,
                0x69e96bdcbf7f8c310a01110e84820003274bf21decae8496]))
              (.leaf 2345 (packHex 0 [
                0x400000000000000030870fe95d1b424d9ed1e038800d0,
                0x20602001204ff09d93020eb501020156fcc035a594c9331e])))))
        (.node
          (.node
            (.node
              (.leaf 2346 (packHex 0 [
                0x200000,
                0x1d483cb5cd8d045e31930b06c058801b8b47020,
                0x1435fef8f7a8cc580000007c18200045a0c6798b9c2a646]))
              (.leaf 2347 0x300bc5e21ad258be2))
            (.node
              (.leaf 2348 (packHex 0 [
                0x20ea16,
                0xe719b503ebb63dc00c4001a282830006d5b3e91474f70f60]))
              (.leaf 2349 (packHex 0 [
                0x600000,
                0x106090ccc10b10166501f890a209c0046c807080,
                0x3b3b304bf617b625080000c618700133d29bcff10618ae2]))))
          (.node
            (.node
              (.leaf 2350 (packHex 0 [
                0x105b6a,
                0xa760169d3a8c4200ce001c442810004d8c1e49139e8a516]))
              (.leaf 2351 (packHex 0 [
                0x200000,
                0x15399b48c17e8c9b001b2854bb1a6250428cc809020,
                0x4dcf49e988d12a8b400025c202000d9311fc52171d08da])))
            (.node
              (.leaf 2352 (packHex 0 [
                0x120000000000384a6b1899503ac,
                0xdc453947bca3e85e507a3141220000000000000832ce156c,
                0x8a7c16b1c47836c3b041c02a3742038000000000000010d9,
                0xae71affd017d4a8d7083702de00e95c3860b6eb4654cfcb5,
                0xad478800fe00284e305001628f662f7698f6f3c00037b102,
                0x801c62e18b7c0fde815700004c8614000580b61b3b6d74e7,
                0x20a00155f0a949d5f501a2c08900039a71c39b5bc897e6]))
              (.leaf 2353 (packHex 0 [
                0x102e07,
                0xaafff005f4167e6010200292e301000471223b05f94f000e]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2354 (packHex 0 [
                0x10b639,
                0x9282ab24738694801000028683010002da9b72f4dd14fe46]))
              (.leaf 2355 (packHex 0 [
                0x8000000000007e58c7bd2ac9516cef,
                0xc3847e630c4280443d1920c00000000000000046120780f4,
                0x77ed953204c06c80184b8c080022d37e196bb466e7400004,
                0x504040000b5e228e2ffd8763c0840003598b388179202c4e])))
            (.node
              (.leaf 2356 (packHex 0 [
                0x800000000000ce6d06658ab1,
                0x6f25ae6a5baf8c9114e123c42481000294ba5cbb0fe8ad72]))
              (.leaf 2357 (packHex 0 [
                0x400000,
                0x37aa695071aa2b834b423f1111614d40fa6c08040,
                0x2dab64e9656045d0540001761840002e0dfe5a6fcf3500a]))))
          (.node
            (.node
              (.leaf 2358 (packHex 0 [
                0x200000,
                0x63d5a5f3bb425f6564374708807a802f4787020,
                0x15c6f32ff1c2637e0c0000a218200038d16c18463846ce2]))
              (.leaf 2359 (packHex 0 [
                0x200000,
                0x2b2cfd242bd03ad031d207cff71da2ba435ac789020,
                0x66d58983a1f056f4580002b6202000646d25588a5a3113e])))
            (.node
              (.leaf 2360 (packHex 0 [
                0x5000000000003e96b9,
                0xe6321196de4dcc6a5c71ca29883171d49080000000000000,
                0x63186183097db62410dd560f00cc8045f88e0c02fb471ea,
                0x5bec2a185e001f8003180a0800729d902404fe3dc5880001,
                0x183040001f82981e9687547ac0850008675387c3b0420c9a]))
              (.leaf 2361 0xc82b92f9f3946682a))))
        (.node
          (.node
            (.node
              (.leaf 2362 (packHex 0 [
                0x80000000001647874e75444aad6d628d1,
                0xd5df2a247747a18d490c000000000000005da5a3df4e14a5,
                0xf13488a20e40c0803f348e10001e937de8222ed221500008,
                0x2c4080007f6f9d768bc0dad84088004845032b680231ed44]))
              (.leaf 2363 (packHex 0 [
                0x200000,
                0x3ec41f2e21b56c73045b6bf310a13640de3748020,
                0x65a9b46b38443eb2e40001601820010a34c9efd5548d3ae])))
            (.node
              (.leaf 2364 (packHex 0 [
                0x40,
                0x7ae541c26b2660ecc00051e2030005f0e8e19903993b2e]))
              (.leaf 2365 (packHex 0 [
                0x60000000000000072de4e88cf114a,
                0x14b58fd61000e280530f8e08001c55013a0dcbb572d80009,
                0xd04040002efdd8613c5fdfd340830007c9e41215f367965e]))))
          (.node
            (.node
              (.leaf 2366 (packHex 0 [
                0x200000,
                0x2fca74e8512476b1c2de5050c20c9006bddc8020,
                0x15e666bb256b178940000f6182000692a77254b28fdbd2]))
              (.leaf 2367 (packHex 0 [
                0x20,
                0x19500c5039f406176000048e2010003027bbea1c8261e0a])))
            (.node
              (.leaf 2368 (packHex 0 [
                0x100000000000000,
                0x78e6e3b2bb941cafc45197a15414d809e128e1801305a7b5,
                0xaad926ac44802d0005b38a140262f2961ba93cd9b7b80001,
                0xa430a00131d6da5860a151db00890002023b0467c6ead528]))
              (.leaf 2369 (packHex 0 [
                0x800000000000075d91835744,
                0x4db89f4d04418930b3c08e1504010003e67f66d1e3be849a])))))))

/-- Kernel-checked Algorithm 1 certificate for `2306 ≤ b ≤ 2369`. -/
theorem certChunk_036_ok : ∃ node : CertNode, verifyNode node 2306 2369 = true :=
  ⟨certChunk_036, by decide⟩

private def certChunk_037 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2370 (packHex 0 [
                0x300000000002659ed063c9be5ece8f45b,
                0xb1cb21e34c449a8189043b81f3f591d4d1b669240224005b,
                0x4860200082586b09c4c4da06c10300341704d3e0d5e85ee2]))
              (.leaf 2371 0x4d3553577284a11d0))
            (.node
              (.leaf 2372 (packHex 0 [
                0x200af3,
                0xd5b90b895566e70007c000c1628300238b6b97765fdd5bf8]))
              (.leaf 2373 (packHex 0 [
                0xc0000000000000012980058fc797604b981ce03ec00f8,
                0xbc6080042db5e4e81fa56de881080002a7cbc65204b97d00]))))
          (.node
            (.node
              (.leaf 2374 0x297fe01087e40f604)
              (.leaf 2375 (packHex 0 [
                0x200000,
                0x4d652073ba9a6b7d3776fc4f12015d410ee588020,
                0x299af7c57e4623bf3c00018418200027cc80585aaeeefe6])))
            (.node
              (.leaf 2376 (packHex 0 [
                0x30000000000002c1b9e9cdf5b3f05d5ae,
                0x1d9112a16ec1259e0804012fde22a0ec885cabe0013c0024,
                0x20502000cbc281cc2c5671d6010300050728e49b0205aa86]))
              (.leaf 2377 0x21494fdbefcb010f9a))))
        (.node
          (.node
            (.node
              (.leaf 2378 (packHex 0 [
                0x600000000000193bf6faf5abe6ef48dc0,
                0xe9251481a3816f66080807294e2b1194d127330801580029,
                0xf4506002a709e6258e89b56a01060010e1bb3e3ddfa1cad4]))
              (.leaf 2379 (packHex 0 [
                0xa0000000000003,
                0x1037394f061352e391c1f961a41c001027d9010f2441b037,
                0x3a352e0113805580106b0c0c009deed2f0031a2e6d780008,
                0x544060014a20c9c1a034cb74010500023fc69187b340f4fc])))
            (.node
              (.leaf 2380 (packHex 0 [
                0x400000,
                0x108fb74cf067d39542a4d4970ea10340a4ec48040,
                0x1b24382524f2f91ddc000130184000531daaedb37b49838]))
              (.leaf 2381 0x2000ae6f549d7a99f6cd0)))
          (.node
            (.node
              (.leaf 2382 (packHex 0 [
                0x100f8b,
                0xd014477ab8e9f020088000e0c2810013330f18018c5e7266]))
              (.leaf 2383 (packHex 0 [
                0x800000000000877eae542ea3,
                0x86f7a6ecece68b40ede0e2992401000321a3e09f491b9162])))
            (.node
              (.leaf 2384 (packHex 0 [
                0x20,
                0xcf30426417263db8c0003fa2010009763481e352d02586]))
              (.leaf 2385 (packHex 0 [
                0x200000,
                0x20e76c0217ec4e828fd97b07a06a402549c7020,
                0xb8efeee58d8c8389c000090182002437c1ce51e577b18c]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2386 (packHex 0 [
                0x156390,
                0x698dcbd57bdbb0c01a8005e1a3010003b0bb779392030d96]))
              (.leaf 2387 (packHex 0 [
                0xe0000000000070521eec077597cc116faaace31042d844d,
                0x2a9218000000000000057f8d28da39f2bfc0cc4d5c268243,
                0xf9f41c2a1e721ae84c30bf2d0d5009d001c5e182001fcf,
                0x44e1a2b0430ca000019c0810013fed3107b7bc05e2200001,
                0x743080029465e0a4d85762bc008700023036bd5fca06736a])))
            (.node
              (.leaf 2388 (packHex 0 [
                0x1003fb,
                0xcbb7b7c4ce9410e0070000a6a2810003a0aed517751bd8a2]))
              (.leaf 2389 0x100065da3c7321dec9908)))
          (.node
            (.node
              (.leaf 2390 (packHex 0 [
                0x8000000000002a440e193ba2eb35f2,
                0x2ebf1fe2c83a7837188900c0000000000000008234c7bca0,
                0x73a110b0f7c0628014ae8c0800069c3e9103071891a00003,
                0xe04040010bc3c948836fa180408400112e569c99e78254c6]))
              (.leaf 2391 (packHex 0 [
                0x800000000000012f7d6d8f4d,
                0x3d908d7170fd859059802c80c381000220cc120a8085ab94])))
            (.node
              (.leaf 2392 (packHex 0 [
                0x30000000000010f5ea1714d78861ca143,
                0xffc715c1c6c1a469480408d15b7663e03de9b604016c002d,
                0xe4502001829371c9ef05c9b4c10300071ba34047ebf28738]))
              (.leaf 2393 0x100048a8c6bb5913c78be))))
        (.node
          (.node
            (.node
              (.leaf 2394 (packHex 0 [
                0x600000000000016523,
                0xbf74951c0b077c62ab11814d40fa91080a0000000000000,
                0x254309393c10ac8818a2e20c409d002d1f0e1004b8b85bb,
                0x91d5b3b75180250004100a0c00463e0f93b3599d48880002,
                0xec306001568236c5fbb24539c1060002cc4c510b13d022ba]))
              (.leaf 2395 (packHex 0 [
                0x8000000000014bcf19ef9231,
                0x953097e05f0d8e514c218b2d448100040b534ef38fd50272])))
            (.node
              (.leaf 2396 0x100057b443d7c548ebff2)
              (.leaf 2397 (packHex 0 [
                0x1800000000001eac52cc1533723a891,
                0x6ebc62638851a06005292240000000000000006df24b16e3,
                0x8f28cb3415c07e001f5d8c1c00a7d29159ba90e122e80005,
                0x1c40c000c2e620127662fc03808c00023dafda63b50e3b22]))))
          (.node
            (.node
              (.leaf 2398 (packHex 0 [
                0x800000000000003a5461d0f4,
                0xd889ab74daf484c047601e810381001bc4f3d6352e899af2]))
              (.leaf 2399 (packHex 0 [
                0x140000,
                0x35900ce82a616f981e136fb43d044e02d91c2020,
                0x117c404069b1122d62a7280ca002b39181,
                0x80048d742bb732dd35c7000147880c01547b5b6d0da90498,
                0xa820600048fe1ff6b1ff641340850007f6343b3862304910])))
            (.node
              (.leaf 2400 (packHex 0 [
                0x140000000000132aa8e507f0e48bcdf779497632044e,
                0x485b6922400000000000023270335267ffdcfc10a273434,
                0x37101f63b2042e8ff5e1a11ff4f8b54903602c000d9de38,
                0x71693d46122bc627d27e60118002f42306008b4fad891dd9,
                0xdb20420070000a40286007841ae9c0671c043da00011c102,
                0x8000763a7b3e866eccbd00001e8614000d18d968eb1741d6,
                0xd020a0007c019cb1851555f2c08a00030f39acbf0a44510a]))
              (.leaf 2401 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 2402 (packHex 0 [
                0xa000000000001e0120,
                0xfc032fa49df89f3c43d19022742432d89100000000000000,
                0x2cb8e6ea07afbf006f4cba0d80b000367d8e18034c19a8f,
                0xf6ec7dc29e801c0002900a18003a0b3c8cc4371b07180000,
                0xf430c00b0e3632c7619ebe31c08a003a36953a430911aac2]))
              (.leaf 2403 (packHex 0 [
                0xa000000000000267c388eee3f36ffc,
                0x5ffdb0a1e8227016cf590100000000000000004d14fada49,
                0xa80f82e8a0c0650015a10c0c00116afa4c3d23e13a48000a,
                0x404060010bacd1f8461ade3a41050015c4dc0ea8c1409080])))
            (.node
              (.leaf 2404 0x1000f7858891d204a6848)
              (.leaf 2405 (packHex 0 [
                0xc00000,
                0xd06ca58db01c470cfd2439b491c428e03024c090e0,
                0x2ad654ba655818033000029020c0007ea756ec88fbdbf5e]))))
          (.node
            (.node
              (.leaf 2406 (packHex 0 [
                0x100a30,
                0x7c25982de656004008a000e7028100025633300d474f826a]))
              (.leaf 2407 (packHex 0 [
                0x200000,
                0x18af23bd99c79f097f499601f1d82b4c34f8b49020,
                0x800b10126907265240002b02020002f46caf191b03ff5a])))
            (.node
              (.leaf 2408 (packHex 0 [
                0xc0000000000010d,
                0x79667d21c21ec441c7953223029c81f79310140000000000,
                0x2892c8538e2da556d43b1c09d802d4b8c100d5b84210,
                0xb510b947c100250004130a0c00c90d84794d3067b2780002,
                0xec3060030691e8c1f36d95f7010600139ffc65bc0d814654]))
              (.leaf 2409 (packHex 0 [
                0x126240,
                0xb5eebb651fb812a01260032f83010006a6647f91ba77330e])))))
        (.node
          (.node
            (.node
              (.leaf 2410 (packHex 0 [
                0x800000000000aa34a5a7a6320b9a9d,
                0x50f8ce38451185effa120c0000000000000012473574def,
                0x4ddb1bfb5cc07d801f1b8c080045f1478fe23685d5d80005,
                0x144040002e52af5fb9a4b231c08400061ec8c69e451516f2]))
              (.leaf 2411 (packHex 0 [
                0x10eae3,
                0x3054f711ba920102002940301000326a0e3af3bf0f9fa])))
            (.node
              (.leaf 2412 (packHex 0 [
                0x400000,
                0x1dc17016ec9dfaf835e6caa871962330257d809040,
                0x21a7d30f154013daf4000242204000319454bf51b2cae06]))
              (.leaf 2413 0x2000656823b4c69c35cd4)))
          (.node
            (.node
              (.leaf 2414 (packHex 0 [
                0x20,
                0x162255a4d404434eb800063c2010006ffcea20ba5166cf6]))
              (.leaf 2415 (packHex 0 [
                0xe000000000001a97dc5e5b7602a66e38f744e314435045a,
                0x159218000000000000025e5814fd94a9e3953541ac268247,
                0xfc651c29985c9908948f47fe98c009d001c97182000fb2,
                0x79fd30f1c4defb00019e881000b1386ca6a9586fdb680001,
                0x743080014b2562159a76e54e80870003f680993b4ce85696])))
            (.node
              (.leaf 2416 (packHex 0 [
                0x80000000000013263da2bd36,
                0x1b30a7ab1c078980bb80985b84010003e57c1bf4660a1e5e]))
              (.leaf 2417 0x10003cd8b2eb13637d686)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 2418 (packHex 0 [
                0x80000000000130b60786165464ba3d,
                0x59d0e163c059106f0f3920c0000000000000005f3809ae77,
                0x5aace165fa40870022f88c080031ab0f3b064f89c2000005,
                0x80404001040b768ac07a1dbf00840004044aa6dc64fe2ce4]))
              (.leaf 2419 (packHex 0 [
                0x140000,
                0x160fa829eda0375de4f69228c4685490403842020,
                0xecc3684629e117aa42db80ee0038db181,
                0x80092ae46c6a395128b9000192880c0079c86ff5e76bfb57,
                0xc020600058eaab416b1d29e4c085004936699f809ba7a2d6])))
            (.node
              (.leaf 2420 (packHex 0 [
                0x30000000000003141fc4970fd5aa5b0dc,
                0xa0f711614b40f7ee080403d744af0745077946b401240020,
                0x405020005834bed0ef22a9ec010300029d4f7037c6c5ad72]))
              (.leaf 2421 (packHex 0 [
                0x200000,
                0x1ff505226dc512683f0218f0c20c8806b63c8020,
                0x2877b87416844b8c840000f4182000795dd522a7b9e20c6]))))
          (.node
            (.node
              (.leaf 2422 (packHex 0 [
                0x1962cc,
                0x4bc97b96a7936b80176004c36301000ca6354761bfc2b814]))
              (.leaf 2423 (packHex 0 [
                0x80000000000001203924230c,
                0x2845632bfea987a08a805c02e4010003af1cbe6392389d68])))
            (.node
              (.leaf 2424 (packHex 0 [
                0x200000,
                0x9852d252e1b28b979ab4f068054c019a0c7020,
                0x8d860d78eaca256dc00007618200031cc0916476c3595e]))
              (.leaf 2425 0x1000213147d15d7a47644))))
        (.node
          (.node
            (.node
              (.leaf 2426 (packHex 0 [
                0x1000000000000007eaf854935,
                0x8232fc1b0ae7859059802c6b038200069d7f740b5f88a46e]))
              (.leaf 2427 (packHex 0 [
                0x200000,
                0xe635a3e42b76d10788b4df09a090c03e6487020,
                0x93683e7ede52cf0240000ba182000819ce3aa2833efc3a])))
            (.node
              (.leaf 2428 0x1000214f5156c5b41d61e)
              (.leaf 2429 (packHex 0 [
                0xc000000000000000c452a972f75e625edfc3e03f800fd,
                0x9c6080038dca339fe2cbb72001080004c906c22f903a4b1c]))))
          (.node
            (.node
              (.leaf 2430 (packHex 0 [
                0x100247,
                0x1ac10e96e071f960076000b46281000264aef6da6c24d48a]))
              (.leaf 2431 (packHex 0 [
                0x20,
                0x1544a917709f77d2940007b42010006ca7752d3782c606c])))
            (.node
              (.leaf 2432 (packHex 0 [
                0x9df6cd6a8a720b1735058038000cd,
                0x8460600090ab1f2de4d96b918105002d1c3901878fa54d12]))
              (.leaf 2433 (packHex 0 [
                0x8000000000019971c51c2039,
                0x23be0099d4878d512cc14eeb24810003d1176ab03d19af6e])))))))

/-- Kernel-checked Algorithm 1 certificate for `2370 ≤ b ≤ 2433`. -/
theorem certChunk_037_ok : ∃ node : CertNode, verifyNode node 2370 2433 = true :=
  ⟨certChunk_037, by decide⟩

end Papers.arxiv_2406_06191
