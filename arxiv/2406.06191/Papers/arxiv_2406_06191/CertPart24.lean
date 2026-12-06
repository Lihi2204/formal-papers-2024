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
# Algorithm 1 Kernel-Checked Certificate Part 24 (`5250 ≤ b ≤ 5569`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`5250 ≤ b ≤ 5569`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_082 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5250 (packHex 0 [
                0x200000,
                0x460869587ac4398f926ac1d0b20b240585ec7020,
                0x2b4f0d1cf0229cb9c0000d01820004f158e10436a167e2]))
              (.leaf 5251 0x251fb6e220a459e1c))
            (.node
              (.leaf 5252 (packHex 0 [
                0xc0000000000006b8c9ff8c13ce9b8,
                0x4f0bba261e021e8163858e1002f8d829be21f5d7e2a00018,
                0xbc4060002841e7e894be4caec08600041e67a06eb5ff249a]))
              (.leaf 5253 (packHex 0 [
                0x318500,
                0x868fbbedfc5471c00ea0022d42840002dc141d0fdf9e4074]))))
          (.node
            (.node
              (.leaf 5254 0x243213ebcc0500e5a)
              (.leaf 5255 (packHex 0 [
                0x20000000,
                0x415b47c7de289d58591c0f81fd00c9d6181818586,
                0xeff7dff6b316a50003f008080063592bc523b2227ee00001,
                0x38304000806e702650eeacac808400024d17c3483f14c06e])))
            (.node
              (.leaf 5256 (packHex 0 [
                0x20000000000009d1c2dad64aa2d84ead00313c5,
                0x8073806bdd820380000000000000fe36185ebacd8e49ef0b,
                0xd084e04a402097838600000000000000021015f4a76af973,
                0x2a19e7017e004ec828500982e40fbe59917a4400005f3102,
                0x8016788c09136d98a7ce0000730610002086c64c0b0b5612,
                0x18208001602be1e8f0d1b330408800075b9d36098f51fd0e]))
              (.leaf 5257 0x23b5f3e768d856c08))))
        (.node
          (.node
            (.node
              (.leaf 5258 (packHex 0 [
                0x200000,
                0x4dc9b7ddf7a375334ffb3d8cb1fe30543fa3308020,
                0x5fde5f10c527c2340002c21820003bd59b09d5f7d90ec]))
              (.leaf 5259 (packHex 0 [
                0x20,
                0xcc609cdc6030e8f1400035820100023bb4159a66ade946])))
            (.node
              (.leaf 5260 (packHex 0 [
                0x100000000000004ff180dfdf9,
                0x20ed5384d121877084e055d30382000f7d90e386313a3362]))
              (.leaf 5261 (packHex 0 [
                0x400000,
                0x1424fdd7d9cba73fea7692ef0ce0db807d0847040,
                0x1225892be640a646c0000f61840004f214fb551601c3a6]))))
          (.node
            (.node
              (.leaf 5262 (packHex 0 [
                0x1be8d1,
                0xc39d0c1c2e01700019c00593a3010003fe30ccba87b7ac8a]))
              (.leaf 5263 (packHex 0 [
                0x800000000000eec7d1cbf6f4d15228,
                0x90f82fa39853d8646a4900c000000000000000c00c0b178c,
                0xe2709d2cdb407e801f640c080015e6365b9ba25645e80004,
                0xe83040010d016fe92a3ad1f040840014438000ccc4fb6f08])))
            (.node
              (.leaf 5264 (packHex 0 [
                0x3000000000002a22f51930e1b227d961c,
                0x529118a21a022c6b88040be5b05759dc5ed87820018c0034,
                0xf0502000910b4f891e72181ac1030008880a76c5795391bc]))
              (.leaf 5265 (packHex 0 [
                0x1258af,
                0xe0e74fc5d65ef46014c003e562810002334c6593917b51ee]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5266 (packHex 0 [
                0x40,
                0x11d3dada60f65b172800047620300037d0aaf86ebd1d3a6]))
              (.leaf 5267 (packHex 0 [
                0x4000000000000002efa6b78d86cffb8e90d2e073802ad,
                0x186020000f394acc60a4f35cc1020003625b387c789a9586])))
            (.node
              (.leaf 5268 (packHex 0 [
                0x10000000000000051637bc,
                0xfa3f5e793b3df7b03ee018b103010003f281fd90bcfa5008]))
              (.leaf 5269 (packHex 0 [
                0x60,
                0xe84e787c50af4658fc000b36205000ab5ef725392d779c6]))))
          (.node
            (.node
              (.leaf 5270 (packHex 0 [
                0x6000000000000023ccd51239ca947,
                0x17395cd617817e80c6b28e0800b17a4d7fd5c0df6a580010,
                0xc840400535ccada6bf088521c08300219e95ab9bf3360176]))
              (.leaf 5271 (packHex 0 [
                0x800000000000634f93832a96e0c4a1,
                0x3e15a162d43bc83922b900c0000000000000005dbb374de8,
                0x14cdb62deac0620014900a08001b040b5205cc2ff4980003,
                0xb030400216e05af2f4febbefc084001290ac48318f94ae8a])))
            (.node
              (.leaf 5272 0x1b38e21231e565de00)
              (.leaf 5273 (packHex 0 [
                0x600000000000189e26f0cb486c0f75738,
                0xc9cb15c1c4c1a13008080931ed12d003ecfd57480160002b,
                0xb0506000cac65c77afd422eb4106001df33940f74b6537be])))))
        (.node
          (.node
            (.node
              (.leaf 5274 (packHex 0 [
                0x8000000000005d037262acc1,
                0xe9fe4138d7498b80f540ee898401000539bd98a265c85eac]))
              (.leaf 5275 0x253330055765895a4e))
            (.node
              (.leaf 5276 (packHex 0 [
                0x10000000000001ef7c4207e71,
                0xc697bc9f47318820968069a603820007d3f7380f26e35050]))
              (.leaf 5277 (packHex 0 [
                0x600000000000036f7857ae252bec6,
                0x8dfa25121cc2000142c30e08027390a7133e725adc580017,
                0x30404001294b9ee7a69d3f69c0830002fe75b231ad1f760e]))))
          (.node
            (.node
              (.leaf 5278 (packHex 0 [
                0x20,
                0xb8736fca391eb97000036c20100090b65892427003166]))
              (.leaf 5279 0x443c39bcb64cb4118))
            (.node
              (.leaf 5280 (packHex 0 [
                0x100000000000008,
                0x3b94073de329f930bd585be1fc2490192d40e18c407d6ec4,
                0x9b487531878043800b1f0a1400a976c2647f35dffe380002,
                0x7430a000fbdc6a7ab4c06a40c08900be30e291daa5df367c]))
              (.leaf 5281 0x10003fce81947a0752a1e))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5282 (packHex 0 [
                0x20,
                0x35640a79f6633629400032e20100024711985c21865f72]))
              (.leaf 5283 (packHex 0 [
                0x3000000000000e562581f704858816607,
                0xf90b1661d741be4788040669b44934a91464556c016c002d,
                0xb05020004f7a8c646bb9a2204103000717fd69691254f3a6])))
            (.node
              (.leaf 5284 0x2b3129fd59c5a4d38)
              (.leaf 5285 (packHex 0 [
                0x304f98,
                0x999b6e24b7896ce00ba0017e02840005948435c60736a31e]))))
          (.node
            (.node
              (.leaf 5286 0x2442f868e1fdd1484)
              (.leaf 5287 0x28b23fadadd314cf6))
            (.node
              (.leaf 5288 (packHex 0 [
                0x400000,
                0x65a9238cc86f00e288e4927312215f0110f6c7040,
                0x1faa42b1077e3e99d400016c184000c4981ccc9775d757c]))
              (.leaf 5289 0x4dbaf7df09e9a7538))))
        (.node
          (.node
            (.node
              (.leaf 5290 (packHex 0 [
                0x8000000000000bf10453e4fe,
                0xdc1e5a1b500e88a0a3c0799de381000743e7a8fefdd78908]))
              (.leaf 5291 (packHex 0 [
                0x4000000000000006292c889cdf8b7ed30b7ca05d401e1,
                0x86020046e1b3edb75b66c7cc102000242b11a7a7bf24144])))
            (.node
              (.leaf 5292 (packHex 0 [
                0x3000000000006da4288720728b9e65d48,
                0x8371d82b7c355f588041a2ab4ed8efa235d16f401d80046,
                0x6c5020010cf273706e069690410300142f3d6f8efe503dc6]))
              (.leaf 5293 0x100043b960402e27d4b2e)))
          (.node
            (.node
              (.leaf 5294 0x12b2c8db2bfea7077a)
              (.leaf 5295 (packHex 0 [
                0x40000000000000028b327d82219eb0f21a12e058c01b9,
                0xa86020033bb4d25fb7b65bd201020005e4eca572221d0078])))
            (.node
              (.leaf 5296 0x4687065c96b7a0e6e)
              (.leaf 5297 (packHex 0 [
                0x80000000000000003b7384eab1b3481f217f6037800ca,
                0x8c606001b72370ff47e8130b410500031c3b41182df0058e]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5298 (packHex 0 [
                0x20,
                0x4d2992719bc4c0b4480006682010003461d542033c732d4]))
              (.leaf 5299 0x7b42648f92531335c))
            (.node
              (.leaf 5300 (packHex 0 [
                0x10000000000090732ed4b22fc9742b4,
                0x81519c2394530062bca9018000000000000000c5f02244d1,
                0xdc84b13f26407d801efc8c100022c2ed4116f090f1100004,
                0xdc3080024fc312224775c842008800056154630788feb460]))
              (.leaf 5301 (packHex 0 [
                0x18000000000003ae4a71a4c73,
                0x1571afb6b43f8bd0ff40fee1a40300057e456d8b2b7e4c2a]))))
          (.node
            (.node
              (.leaf 5302 (packHex 0 [
                0x30000000000094c7b2f0cdda704e87e87,
                0x112b1e42d00387ea0804130f1092081c882d3dd001e00049,
                0x24502000cc4be3cf8ffb4480c1030007725c3c7137247b1e]))
              (.leaf 5303 (packHex 0 [
                0x200000,
                0x585adf888185dc2d80589b08f1e82d9839bcb48020,
                0x50237cc2b94170cfc0002a018200021493bba0d6fa2a1e])))
            (.node
              (.leaf 5304 (packHex 0 [
                0xa0000000000003f1590fb71a721e65,
                0xa05112e1e021c8161208e1000000000000000043ce918630,
                0x388372cb3740620014848a0c0048bcf3363fd983a0200009,
                0x884060011a5359c83b7e1581c1050004db60b55245c4cc56]))
              (.leaf 5305 (packHex 0 [
                0x40,
                0x6fd406ccfd7f0bcd640008ce203000e5189859f9939ffa8])))))
        (.node
          (.node
            (.node
              (.leaf 5306 (packHex 0 [
                0x800000000000022bccaa4e99,
                0xe6e49b1be7ff883098806c1863810005c02370f46b4a239e]))
              (.leaf 5307 (packHex 0 [
                0x200000,
                0x16215916f40e143bf63305b0ac0ab00525647020,
                0x21112c5f5f630cd9dc0000c8182000e2277488fab417eca])))
            (.node
              (.leaf 5308 (packHex 0 [
                0x400000,
                0xcb2adfd31c01bb70922ed28071c428e03024988040,
                0x14aeccb71c07794825c000266184000754820b5220c7f84e]))
              (.leaf 5309 (packHex 0 [
                0x40,
                0xdd5a9e950d116754c00057c2030008bfedeaac90655724]))))
          (.node
            (.node
              (.leaf 5310 (packHex 0 [
                0x400000000000000048310032b27fb1b8c2cc605e401e9,
                0x602000635e4b644f735233810200055e5a9ce22c5bbad8]))
              (.leaf 5311 0x4cd02b8b546f8e07a))
            (.node
              (.leaf 5312 (packHex 0 [
                0x400000,
                0x6972ac2929b42a0c9e142930b80b9405e3047040,
                0x1c2b10a2764fbf2ce140000d61840002d32e67ed1c25af06]))
              (.leaf 5313 (packHex 0 [
                0x40000000000000002d7ae4e1820f78aec792202f8009c,
                0xf450200542d671c26c3ce29541020007dcccc6edf2d66abe])))))))

/-- Kernel-checked Algorithm 1 certificate for `5250 ≤ b ≤ 5313`. -/
theorem certChunk_082_ok : ∃ node : CertNode, verifyNode node 5250 5313 = true :=
  ⟨certChunk_082, by decide⟩

private def certChunk_083 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5314 (packHex 0 [
                0x80000000000007eccbb8e73a,
                0x8cbca7ff4a678800934065f2c381000293dd82834deb940e]))
              (.leaf 5315 (packHex 0 [
                0x20,
                0x1f8a0614a411b9e7180003162010003b13d6a0baa2c7ae2])))
            (.node
              (.leaf 5316 (packHex 0 [
                0x800000000000030cf2d7dd48,
                0x482ad956585a86a07100418523810010e20e2a2340880f4e]))
              (.leaf 5317 0x20002cb7707561be741d8)))
          (.node
            (.node
              (.leaf 5318 (packHex 0 [
                0x80000000000000f4f3106e10,
                0x89c1070d0a2085d05f003114838100052d954545c30ce262]))
              (.leaf 5319 (packHex 0 [
                0x10000000000000026f057f,
                0x2eae4f440d95b6303660135cc301000895266a27411b982c])))
            (.node
              (.leaf 5320 (packHex 0 [
                0x30000000000006962f8c2af65bbe54da3,
                0xf2db12a16d01235d880402068ed4c37d18264a0401300022,
                0x605020011d02efbd47a74de4c103000a906032b3447d5fe0]))
              (.leaf 5321 0x100030c7d2157d5e29970))))
        (.node
          (.node
            (.node
              (.leaf 5322 (packHex 0 [
                0x1000000000000000571418,
                0x60115db8d2115b021a008bb43010002b8be991ea28ce354]))
              (.leaf 5323 0x223ec37ee9ac952fa))
            (.node
              (.leaf 5324 0x1000328f5dbb5da441360)
              (.leaf 5325 (packHex 0 [
                0x24000000000000011de37b7d6ca,
                0x8dfe76efdc0ef005adc0c1c3d467b9e57bf8b2d78b00009,
                0xf440c0027d1b42455b9b5400808b00032fc464ebe517942a]))))
          (.node
            (.node
              (.leaf 5326 0x3836834290c6a442e)
              (.leaf 5327 (packHex 0 [
                0x140000,
                0x35200103b524ce6d06cb4273c6608d2096b9b2020,
                0x92cf435a3f294b5cb50458161006d97181,
                0x80674c7b2149ea864c4300027d080800051d65eefd9cefa2,
                0xf820400044360c09e7e148e9c08500df21c48753d89f6d4c])))
            (.node
              (.leaf 5328 (packHex 0 [
                0x240000000000031fc6918efd,
                0x903b4222e7615452068305ae3b20400000000000000cc343,
                0x55629aaa7ccdd697d85004ce02285a387000000000000000,
                0x2096a53813539dcd0e32f01c60068e63060764bca4b5e198,
                0x5ede0800a60013ec28500208668e0ba56677e060001e4102,
                0x800278e81e7fa020bea900002d8614006a2ad3a361ed99f9,
                0xf820a002b45f89ff8bbc0e2cc08900025f30b798bf9d59f0]))
              (.leaf 5329 0)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5330 (packHex 0 [
                0x100000000000000,
                0x1e65f4677a37ffd8d32b492140133808a1d0e180a67de880,
                0x3382b0dcd880298004fb0a1400a0ac810565cf4e4e900001,
                0x6c30a000f573f3319acef77a0089000a25ccfcfe387539d4]))
              (.leaf 5331 (packHex 0 [
                0xa0000000000088a6988fd732a739ec,
                0x832a0de33046984b6681010000000000000007c11447bcbe,
                0xcf15f1a8c8c0b08036d08c0c0097bd5369787620a7080013,
                0xec406002d1f498f1096aa575c1050004529f3aafd25b3b2e])))
            (.node
              (.leaf 5332 (packHex 0 [
                0x17361c,
                0xd87bb9f788b6e4001860051602810002f800189240e7a462]))
              (.leaf 5333 (packHex 0 [
                0xc0,
                0x8cf511765412f4ab1c0004fa20b0009d76c1b646a203020]))))
          (.node
            (.node
              (.leaf 5334 (packHex 0 [
                0x200000,
                0xfcfb1f9d87caa0c9b2c6f4f106132c0da1847020,
                0x56c9b3fdeb1ee51f440001461820003eb204a6c0ed2b600]))
              (.leaf 5335 (packHex 0 [
                0x20,
                0xd416730ea50ff3fefc000b282010007b6267dd75ffb909e])))
            (.node
              (.leaf 5336 (packHex 0 [
                0x200000,
                0x29da6ba1afd303335b6e22db11541b8c18ef108020,
                0x18f58281a8f68aa7500001ba1820002ec08c8ed71617e66]))
              (.leaf 5337 0x66e7a04f2b9473336))))
        (.node
          (.node
            (.node
              (.leaf 5338 (packHex 0 [
                0x20,
                0x199112cb46ad393a75c000aae20100033aa8d1c96c1677c0]))
              (.leaf 5339 (packHex 0 [
                0x80000000000002004aefdb50,
                0xede87a083b3f858057202a8083810002337294f804f892c8])))
            (.node
              (.leaf 5340 (packHex 0 [
                0x400000,
                0x8f2fec1df8fa4403f69a995b16e1e801d8c8c8040,
                0x5ebe1e52d643a713f40001e0184000272e0311929b4d464]))
              (.leaf 5341 (packHex 0 [
                0x1a7f61,
                0x7c124531184a19c0150003fa428100080f4232099c0eb432]))))
          (.node
            (.node
              (.leaf 5342 0x22038e3c6f391e0c4)
              (.leaf 5343 (packHex 0 [
                0x300000000000faa12c97d3e25d732733f,
                0x1b2d1e22ca837c64480404e93cfad415aaf37bc401e00048,
                0x7c5020001b84705079bae619c10300025461b109cbe24d54])))
            (.node
              (.leaf 5344 (packHex 0 [
                0x11bef5,
                0xdc358663300f58a0118002f0828100136a0e4cf5c2c6cfaa]))
              (.leaf 5345 (packHex 0 [
                0x20,
                0x2b52f98b687db48ab44000fc22010002522ec2727621b3b0])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5346 (packHex 0 [
                0x80000000000021c4d487f130,
                0x8d0e94d5d9c488d0a900803fc38100063206ac13e31dcb76]))
              (.leaf 5347 0xa56c040ca244931ca))
            (.node
              (.leaf 5348 (packHex 0 [
                0x200000,
                0x2b37aeb38dc9bbee5b7073d710c13b40e458c7020,
                0x853ee3d7ce964b3dc00014e1820002d44f4dadffbbdcea]))
              (.leaf 5349 0x100027f41f2be397051aa)))
          (.node
            (.node
              (.leaf 5350 0x2a305f4e845247c4f2)
              (.leaf 5351 0x908b5d944403f1012))
            (.node
              (.leaf 5352 (packHex 0 [
                0x400000000000000024dfffcfa0377a86e379e036c00c6,
                0x686020028533c9b4e1951cf5c1020002212aa1fc054cc168]))
              (.leaf 5353 (packHex 0 [
                0x40,
                0x1427eecf95106814c1c000718203000769ba19fc7955bce2])))))
        (.node
          (.node
            (.node
              (.leaf 5354 (packHex 0 [
                0x1000000000005feaf33027636,
                0x21b385759ae990118642052344020002050f0459c8776248]))
              (.leaf 5355 (packHex 0 [
                0x80000000000000,
                0x5fdb2b47f03fdf068112d9a1b81de8120258e0c347acaa1f,
                0x63e21318e3803a0008a50a080003e7755923ac2fc7480002,
                0x10304001305e7ea489f4a12380840005b19b1a723d4041e2])))
            (.node
              (.leaf 5356 (packHex 0 [
                0xc00000000000000c1125542cdc,
                0x3a2098fbad40cc80461f0c08002d8144226576e42c780008,
                0x60404000c6c0454d4151339340830004d8f197d0c7289596]))
              (.leaf 5357 0x20002d7a6008d919da01e)))
          (.node
            (.node
              (.leaf 5358 (packHex 0 [
                0x80000000000037,
                0xf842c8e886fe13d8c1bb2162d83c783a3da900cee0780947,
                0x4b3699c85f80628014d90a0800552c3d380a668421980003,
                0xb8304000735994de3f97183680840002dc580e5f71474f10]))
              (.leaf 5359 (packHex 0 [
                0x800000000000018a28b99c1f,
                0x1e5af80f937386306700382f2381003eba821fbf3ee103f4])))
            (.node
              (.leaf 5360 (packHex 0 [
                0x600000000000034fee93abbdce555,
                0xa5732ed61d82110154a58e0802e26d2cc4e9df8a8bb00018,
                0x4402000325205dbdac6a995c08300086bd0d716a3f5cfe4]))
              (.leaf 5361 0x28eebee4129911dd6)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5362 (packHex 0 [
                0x200000,
                0x1ff1886bfeed4ab808ebcd784f22235544af65c8020,
                0x5975b441e5486a96c0002fe18200047991088a63a1f142]))
              (.leaf 5363 (packHex 0 [
                0x20,
                0x43e548b46d5fb8961800082820100043c7823276be5a5b2])))
            (.node
              (.leaf 5364 0x34b113e8d9a4c92c2)
              (.leaf 5365 (packHex 0 [
                0x300000000011ec0654ccfb589,
                0xc6112b05fdc69802ada52aa3a4860584e66b211974b006f8]))))
          (.node
            (.node
              (.leaf 5366 0x2044fa9a60cea66aa)
              (.leaf 5367 (packHex 0 [
                0x200000,
                0xf997b3574a9b8f7ac26a4d2719623242567c88020,
                0x35d62dabe39a6b36a400021c182000402dc52170932cc0e])))
            (.node
              (.leaf 5368 (packHex 0 [
                0xc000000000004b8,
                0x1094d2d226ee8db8c2a4f631843c84678210140000000000,
                0x1d3a3e6cc737f9a25f531d40e88056b78c1007d6aa445,
                0x982eb7b6e780318006ab0a0c004544b6a62c788e14700004,
                0x1830600018c75518c6aec6b841060003fcfe1016a1ee4bfa]))
              (.leaf 5369 (packHex 0 [
                0x8000000000064b250e9650e1e513f7,
                0x6941a5e4847330aa78c900c000000000000005ab73c698f1,
                0x86a42e9875c0a0002ea60c0800aa8209d5bee1d9cea80006,
                0x60404001c27da6d220e0d0ffc084001377c6a113779f7e6c])))))
        (.node
          (.node
            (.node
              (.leaf 5370 (packHex 0 [
                0x200000,
                0xdb87246a125ada467b4b2bdbb1ac25c82a3b7c8020,
                0x346b4f927c6fa5274800023e1820009c48870e2be5f74ec]))
              (.leaf 5371 (packHex 0 [
                0x800000000000012be3eb01a1,
                0x8e1b39550108861064e036414381000400872d00d37a12e4])))
            (.node
              (.leaf 5372 (packHex 0 [
                0x40,
                0x369c730fbab12de1000007e220300029a3cfee0702f8896]))
              (.leaf 5373 (packHex 0 [
                0x60,
                0x848dbdbbfc387fda7ec0009182050002b18d6fbee3511c4c]))))
          (.node
            (.node
              (.leaf 5374 0x2e5ace329d3c38a6444)
              (.leaf 5375 (packHex 0 [
                0x200000,
                0xd53581a5d414493a3e0f81c7144199c1617a48020,
                0xd6c52b6ebe7a1f6a800019e182000640362dc723d09216])))
            (.node
              (.leaf 5376 (packHex 0 [
                0x800000000000001072a7b3b6abbfdec39f98e06180206,
                0x64604000142533e43ca83ffb81050004e65332c536aa2322]))
              (.leaf 5377 0x6333e760ae4d3f0f0))))))

/-- Kernel-checked Algorithm 1 certificate for `5314 ≤ b ≤ 5377`. -/
theorem certChunk_083_ok : ∃ node : CertNode, verifyNode node 5314 5377 = true :=
  ⟨certChunk_083, by decide⟩

private def certChunk_084 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5378 (packHex 0 [
                0x800000000001a78147943ce5428b53,
                0xef8a8162fc407840cfe100c0000000000000004297256910,
                0xa062e88a26c0678016958c0800b31d389644e90cd7180003,
                0xec304001350bd1e2be0be3de40840011f24f8ed2bd17e066]))
              (.leaf 5379 (packHex 0 [
                0xa00000000004b69,
                0xa918a5c551c2b5f88234ba48c7478adac610100000000000,
                0x2eae1bd92afc1ba067927fc107806ad28c0c03b98a624,
                0x12ad39b4a9002500041b0a08003e84aa8723e63a64580001,
                0x403040022c81c1e5833d4cdec0850005ca1304fd3731904e])))
            (.node
              (.leaf 5380 (packHex 0 [
                0xa000000000003a53666b76bce9421b,
                0x8347e0e2f840104021290100000000000000035031bf8bf7,
                0xf87024525dc0a38030240c0c0159c4b3e1c1663a5f180012,
                0x10404000abe63065d8b1429e8105045d1b570f0d72c08692]))
              (.leaf 5381 0x10002b96da0221a0ab588)))
          (.node
            (.node
              (.leaf 5382 (packHex 0 [
                0x30000000000013da703e7f53b4c9a8333,
                0xb04b1481a3416f4348040500b46fc018a95430f401500028,
                0x145020005911597e3c343c990103000537f4943b6fb1dc72]))
              (.leaf 5383 (packHex 0 [
                0x40000000000000062cf1045f3e9bb190b02fa058401b7,
                0x4c602002686ed234a8ece375c102000273fd54ea30aa2376])))
            (.node
              (.leaf 5384 (packHex 0 [
                0x200000,
                0x3b2cd28ebc17561476a14a70b40b4c05a4987020,
                0xc6b647093e38b2c8c0000d21820002227a3862a740850e]))
              (.leaf 5385 (packHex 0 [
                0x80000000000016518b3ed384,
                0xb24ea68acc8988409a806e7843810002c973a06e764ebfa6])))))
        (.node
          (.node
            (.node
              (.leaf 5386 0x3c515d9fc2f4599662)
              (.leaf 5387 (packHex 0 [
                0x100000000000000411e343,
                0xb29424325b5a22303b601676230100047b34cc6eaf3aeaac])))
            (.node
              (.leaf 5388 (packHex 0 [
                0x2095b4,
                0x84e441d457618ae01200031262820005beaef7430128f1ca]))
              (.leaf 5389 0x200036999de81441e534e)))
          (.node
            (.node
              (.leaf 5390 (packHex 0 [
                0xc00000000000231,
                0x42a625dcbef45c4d51075628c33f82d41190140000000000,
                0x62361fa2e6a6f7a3faf9bc0ba803bf28c100c7487106,
                0x12afbf8bda80298004f68a0c0388f395386a2dd707900003,
                0x4830600f0f7b8eb2dbe40496810600024cb59aa6b5553b90]))
              (.leaf 5391 0x43aea8f263f54f85c))
            (.node
              (.leaf 5392 (packHex 0 [
                0x8000000000000952fd4bb027,
                0xd1437475177187b08be05d85a381000495a27568f9ead992]))
              (.leaf 5393 0x100040eb449eccd8774ee)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5394 (packHex 0 [
                0x10d8aa,
                0xdc1f6a4f460b31a00ea002322281000254ad042f49254c1c]))
              (.leaf 5395 (packHex 0 [
                0x20,
                0x7556f1f2aaf784542c0008aa20100021e00fcdfb2466ff6])))
            (.node
              (.leaf 5396 (packHex 0 [
                0x20,
                0xc22bd96708afa43dec000ee62010002443ffd5463cfbe6e]))
              (.leaf 5397 (packHex 0 [
                0xa0000000000002,
                0x3ba722a581bb24c6fbd055619c1b380f64a0e11f2524dda1,
                0xc0bcb395158052000f5e8a0c00818d4f267d5df37d800007,
                0xac40600137c2c7967beeee15810500036749f2855fbcdfd4]))))
          (.node
            (.node
              (.leaf 5398 0x3d9a3a66ddbb2846c)
              (.leaf 5399 0x1184f6da2317e2b3d3a))
            (.node
              (.leaf 5400 (packHex 0 [
                0x60000000000000764c2a905b81869,
                0xc603c2de18819600db5e8e08006e04eac0f8d30569980011,
                0xe8404000b975c215df628698c083000e91ca949caccc8192]))
              (.leaf 5401 0x6d562c0a27bec5e66))))
        (.node
          (.node
            (.node
              (.leaf 5402 (packHex 0 [
                0x200000000000162e79f3ba4e49fed382d20d245,
                0x9875b06f5e6203800000000000007ee4c82cc2ee53ef8a08,
                0xd584f04b80217f4386000000000000000169e60139a5ea67,
                0x5be567018200509a28500a5890e998df5bcb8ac00060f102,
                0x800de5d070f198e3b03400007486100007f1c2b5d6cabf32,
                0x40208002457f1b8d3b5e4348008800031dc6665f1f5305d6]))
              (.leaf 5403 (packHex 0 [
                0x80000000000000,
                0x4b8510a9707b4a1c8b7161e17c18700cdef8e0c13af66b30,
                0xa661a4083780320006b78a080024413ebd8d78063c380001,
                0xc0304002d87d7261b8c958bf40840006e6e20947a6805bf8])))
            (.node
              (.leaf 5404 (packHex 0 [
                0x140000,
                0x135eba6763b8a439f40ebd525c710a360c047d2020,
                0xebf9932ccea1c154b615f818d008518181,
                0x8052e0768aeccb177ee50002e1080c000d560d24b61dc4f3,
                0xc8206000de81f5e41b0337e98085000d4d82bfdf86e1e7a2]))
              (.leaf 5405 (packHex 0 [
                0x180000000000001965fb16048,
                0xe307b6c7909785b05b402ded03830015f77ac72cb704d1ca]))))
          (.node
            (.node
              (.leaf 5406 (packHex 0 [
                0x20,
                0x4c7d0e4b482a5c0764000780201000377657e548c81b9d2]))
              (.leaf 5407 0x8d42aa60fe895bd9e))
            (.node
              (.leaf 5408 (packHex 0 [
                0x40,
                0x585c1a3f108c7fadc00037c203000265243f86c73297ca]))
              (.leaf 5409 0x51bd7f4597975823b0))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5410 0x100076b257167704b98d2)
              (.leaf 5411 (packHex 0 [
                0x128a00,
                0xeba98a0ccb699a6012400326a2810003ca36c4079da9f156])))
            (.node
              (.leaf 5412 (packHex 0 [
                0x40000000000000011cfe979ed006d1ff5593e04ec016b,
                0x286020349b25ff84cb0a89f2c102000dd6b8a652fca6b28a]))
              (.leaf 5413 0x1000ef580e50d2aea3650)))
          (.node
            (.node
              (.leaf 5414 0x84f16a3b95594b872)
              (.leaf 5415 (packHex 0 [
                0x200000,
                0x2c809637750ce72669c1d210c40cb406dd0c7020,
                0x1dff733279a64923bc0000e618200075bee74421c9d74e6])))
            (.node
              (.leaf 5416 0x1000618a219c187852452)
              (.leaf 5417 (packHex 0 [
                0xc000000000000026df5342e16b687,
                0x6ea7dcfa134123807e3a8e10043bdb8669ef62f1cb70000c,
                0x60408001293da26633cf6d29c08700020082ebb676c6d4a2])))))
        (.node
          (.node
            (.node
              (.leaf 5418 (packHex 0 [
                0x6000000000000075bfde53dba64d7,
                0xd56ae50221026881b7e98e0803d96d2aae6bac007320001c,
                0x7840200176bd1c15401fc960c103000484a08f7428db04aa]))
              (.leaf 5419 0x2686b7d17ea971260))
            (.node
              (.leaf 5420 (packHex 0 [
                0x30000000000006b15300c8f9d3d8a2bdb,
                0x7ecb15e1c9c1a8d64804054ffbab8cbf93ce3a780164002c,
                0x28502003f165dbf13aaddfb2c1030002fc9031371a673230]))
              (.leaf 5421 (packHex 0 [
                0x60,
                0x4adfadc9d0b64dd7e400037e2050002bb65022c5b0f0606]))))
          (.node
            (.node
              (.leaf 5422 0x4d77dd253460caf5e)
              (.leaf 5423 (packHex 0 [
                0xa0000000000006,
                0x1a4c5cebe66d2600b54939e20c25f81ad390e1098639ac48,
                0x2683e4e373806b8017f78c0c00600e670df6f270d048000a,
                0xb4406000a8d4192b9980c3bd8105000f150a7f2b149341d6])))
            (.node
              (.leaf 5424 (packHex 0 [
                0x20,
                0x1cf9a8a5b9464ff86c00032420100025383294973ef7b12]))
              (.leaf 5425 (packHex 0 [
                0x800000000004451ff0784f31,
                0x3f71517212c28f116601bfc684010006845679722927ca9e]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5426 (packHex 0 [
                0x200000000000000567f843,
                0xb2edc57cdad5267040c019e70302001af8e9f4063f74007e]))
              (.leaf 5427 (packHex 0 [
                0x80000000000155,
                0x90cac9ef59ada89a98f1ad630040e041806100dd1ca96f8b,
                0x16d8c29b1700680016c18c08000b54a9ef12ccc891d80003,
                0xf03040007ef8d747b24f6a6a40840003b432ee666320c612])))
            (.node
              (.leaf 5428 (packHex 0 [
                0x800000000000047c5bd001ed,
                0x4d7d255eb8d78600624033fba3810004db2a8a63a33ff50a]))
              (.leaf 5429 0x40003e7079d3d0a644626)))
          (.node
            (.node
              (.leaf 5430 (packHex 0 [
                0x525f012eb74e1cd40b7f802840077,
                0x205020001156731fb42a883c410200025ae4ba9962413296]))
              (.leaf 5431 (packHex 0 [
                0x8000000000001606648044fc,
                0x63d894bf7cbf88709f0073c323810004ea2b99c8b5f4eb2e])))
            (.node
              (.leaf 5432 (packHex 0 [
                0x3000000000002bc77e6c75a1e50a6518a,
                0x248f1b226902bab7c8042360ed2eff81be180c7001b0003d,
                0x84502001e2c6b95b98727f3d81030011b63ae472571b1f2e]))
              (.leaf 5433 0x2455155de2617b1a8))))
        (.node
          (.node
            (.node
              (.leaf 5434 (packHex 0 [
                0x400,
                0xd034b19cde8280bcab1ad608580368486020,
                0xbc26ea42eea2b76bc0000a2182012b6c6752878f5a0296]))
              (.leaf 5435 (packHex 0 [
                0x101294,
                0xa388f9aa704e32a009a0011662810002a40a554676ecb736])))
            (.node
              (.leaf 5436 (packHex 0 [
                0x100000000000037ca4cf05c15,
                0xe394a8e3eae488f0ace08518c38200020c0bc2b7d6a4ec0a]))
              (.leaf 5437 0x10003827b3c712d203aca)))
          (.node
            (.node
              (.leaf 5438 (packHex 0 [
                0x800000000000e278cfb221d3,
                0x23dc7783e42b8cc11c013090e4010031258b377fdcc9a24e]))
              (.leaf 5439 (packHex 0 [
                0x1c00000000000347000d0a09eb2293db1ea13c4,
                0xf8641054fc22030000000000000024f4506f9ddf39587b64,
                0xb581bf00a21f1829479e73a7ff829aa565d007c001354142,
                0x14f740505b373e2f24000126881000c38f4444195f67ba,
                0x20208002e501cd4427103df7408700057eabc045ec53f31c])))
            (.node
              (.leaf 5440 (packHex 0 [
                0x40,
                0x267d5e74ed739c3b5800066a203000562d1fdde50924ae8]))
              (.leaf 5441 0xbeeef791390d7375e))))))

/-- Kernel-checked Algorithm 1 certificate for `5378 ≤ b ≤ 5441`. -/
theorem certChunk_084_ok : ∃ node : CertNode, verifyNode node 5378 5441 = true :=
  ⟨certChunk_084, by decide⟩

private def certChunk_085 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5442 (packHex 0 [
                0x400000000000000585b0fdafbb55d92e8244e05f801f3,
                0xcc602001268e9bf6c09975578102000346b55c83deea616c]))
              (.leaf 5443 0x3c08ac57f08ca269c))
            (.node
              (.leaf 5444 0x100048259c72e90c2a920)
              (.leaf 5445 (packHex 0 [
                0x60,
                0x412d431e6846276fb38000e16205001ac40dcdd7f2968b2c]))))
          (.node
            (.node
              (.leaf 5446 0x29c4ea945a88db7b0)
              (.leaf 5447 (packHex 0 [
                0x400000000000000031c661270191585400c3a03b000e0,
                0x786020008ad35c3441a5da1141020008c9a9f5c896e6624c])))
            (.node
              (.leaf 5448 (packHex 0 [
                0x200000,
                0x1091393c35bd66e6cb48bd9bf10c13b00e3f2c7020,
                0xa0ed712b4a24c878800014c18200076e6495671fa5afc4]))
              (.leaf 5449 0x688af6c7eef8e51f6))))
        (.node
          (.node
            (.node
              (.leaf 5450 (packHex 0 [
                0x20000000000000009a767f,
                0x88b36a786541d902e000eaa83020005a1415b6d28a99e46]))
              (.leaf 5451 (packHex 0 [
                0x200000,
                0x4c85f2b4629e7a3f23cc6070bc0c00063e087020,
                0x75d4d17eb818454f340000dc182009a8100ffaf20151a86])))
            (.node
              (.leaf 5452 (packHex 0 [
                0x2157a4,
                0x647ab018a69fbae00e60021c2283021b18adebe3d1d3a1cc]))
              (.leaf 5453 (packHex 0 [
                0x600000,
                0x6b37f38cfa83b9cecab4797ff523437945052988060,
                0x2c69c758fb61d84edc000318206000683b932c170ac57ee]))))
          (.node
            (.node
              (.leaf 5454 (packHex 0 [
                0x40000000000000014f96a02dcf90870c1538a04e40166,
                0x3460200063aa7475dcefcedb01020003bb75af796e73384e]))
              (.leaf 5455 0x26ab2eb0e2db6bd26))
            (.node
              (.leaf 5456 (packHex 0 [
                0x4d1750e7fc596abd2a83002d0008e,
                0xdc50200127a32b4efe65a412c1020003c77b9005b4f37dac]))
              (.leaf 5457 (packHex 0 [
                0x8000000000000e758dad145c,
                0x422265a9daa78800940066bcc38100038aa7f4c4e8932a26]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5458 (packHex 0 [
                0x10000000000000024ff380711,
                0x1c5d9d323ba584b046801decc38200024313554b606d9db8]))
              (.leaf 5459 (packHex 0 [
                0x80000000000000be4d4c8841,
                0xd554ce7cde20860062e03474438100753971f07c381d3306])))
            (.node
              (.leaf 5460 (packHex 0 [
                0x8000000000000a,
                0xcefa6a5fa512f908bdb19f620c26481b2e18e0ca309b6e6e,
                0x7ade8dfdf20046000bc30a08001be84956e61a2ede180002,
                0x8830400075c4a6fda70b0ce8408400036a1acb28d9aa9c8a]))
              (.leaf 5461 0x31e95d50814683316)))
          (.node
            (.node
              (.leaf 5462 (packHex 0 [
                0x100000000000000029f958,
                0x21c4eff0587ae5f0218008a2830100037863124d7eb8b8e6]))
              (.leaf 5463 (packHex 0 [
                0x20,
                0x3d968c274bcc081dcc00066a2010007c5198cc8f2065d70])))
            (.node
              (.leaf 5464 0x2eab18a2119b97954)
              (.leaf 5465 0x100127bb0eb7c93f7c1d2))))
        (.node
          (.node
            (.node
              (.leaf 5466 (packHex 0 [
                0x11d347,
                0xd27310dc543705a012a003436281000281e9eaf99c80cc62]))
              (.leaf 5467 (packHex 0 [
                0x4000000000000004d73f802275a0aab66fc160720029e,
                0x4060200110e27b050dd23f734102000435d6b5a9fe0ff700])))
            (.node
              (.leaf 5468 (packHex 0 [
                0x600000000000fccc9820b17a5e666fcd7,
                0xf75f1dc2c00366d30808305151282272e295114c01d80047,
                0x385060025766124d58f1722a4106000919fea31c810e9762]))
              (.leaf 5469 0x10006f7de70bbb324a912)))
          (.node
            (.node
              (.leaf 5470 0x13e9165a02ed46f97c)
              (.leaf 5471 0x4d68e35f218e3ca96))
            (.node
              (.leaf 5472 (packHex 0 [
                0x14000000000000cc7b90c94b4e52d2c,
                0x4a98a961f8242818b888e20000000000000000d78d5af6e1,
                0x4bcd161f0b40670016710c1800f963dc405b365f2be0000a,
                0x3040c0041b3ab01d6cf6d2dc810b000be580672d9c484a4e]))
              (.leaf 5473 0x10007706d20e95c2f7f0a))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5474 (packHex 0 [
                0x140000,
                0xcd038bff6074ed5504822630c67890b09d0182020,
                0x6f59fc211be3d2ddd50af8168007120181,
                0x803789e633577f5a42ef00028c08080017812d5ef15f21a7,
                0x20206000a03cf863d3cffd4cc08500024309144daa19497c]))
              (.leaf 5475 (packHex 0 [
                0x24000000000001db759c7ead,
                0x76e8ad08546b5c5306a805e3f72040000000000000139595,
                0x5f870ac63cc2a631d85104e6023a2c387000000000000000,
                0x9ef6689543a2632aaa3dd01cc006bca306075a8109f566fb,
                0x31b24200aa0014602850022b073e57554da078c0001ed102,
                0x800a42a0a758840b107e00002e86140048e1b9b76b4776be,
                0x3820a006fa0b94c4a607b43fc0890002cdb83fe6920a2ea8])))
            (.node
              (.leaf 5476 0)
              (.leaf 5477 (packHex 0 [
                0x100000000000001,
                0x9bbbbd1cf650cf6e06f5c0a144139808e918e18089eacaa3,
                0xc4d3153ced802a8005180a1400e12d5bbad0fc91e3080001,
                0x7430a018e574733640e5d139c089000402e45f0ac951da62]))))
          (.node
            (.node
              (.leaf 5478 (packHex 0 [
                0xa00000000000596c7f339eadf06410,
                0x5bb3ea633c48584e8a8901000000000000008258680d3ee8,
                0x5c51a2fff740b40038950c0c0188707c85c493a8c3680014,
                0x604060022cee76867fed110ac1050003a6e05107a1649936]))
              (.leaf 5479 0x86b90344883cb0ad0))
            (.node
              (.leaf 5480 (packHex 0 [
                0x140000000000006fbcdc2dc5992b1a3,
                0xb9881121f8243018beb0e20000000000000000567f77000b,
                0x415ce10c9bc0678016758c18010a80b5f4763f0ec2c8000a,
                0x3040c0083f4580839795bddb410b00034bef36b646eac4d0]))
              (.leaf 5481 (packHex 0 [
                0x800000000000024e3360eae0,
                0x46768f212e4786d07600466f0381000291a9591b01d9076a])))))
        (.node
          (.node
            (.node
              (.leaf 5482 0x2e0eb25deaa2435c2)
              (.leaf 5483 0x2eed1c541e1b6a142))
            (.node
              (.leaf 5484 (packHex 0 [
                0x6000000000011eca734f99d1d20c7cafc,
                0xce71de2c10368f2880809724ddcfc3335c04f7401d80047,
                0x545060022af85db5eb85ec6f8106000618559f9d7c2d4c16]))
              (.leaf 5485 0x200028cbdf1cc6fbb4a9e)))
          (.node
            (.node
              (.leaf 5486 (packHex 0 [
                0x20,
                0x6a8ecac86e88f0cfd0000c4620100021dac6d9b7c744bf0]))
              (.leaf 5487 (packHex 0 [
                0x4000000000000001b7d5e10a6bdaa51ead296057801b0,
                0x48602001d495248c4ca904dc810200038ff6bfd7e70c246a])))
            (.node
              (.leaf 5488 (packHex 0 [
                0x1000000000000003d9f412,
                0xd48570dc0be064903d6017c00301000661d83f45cc62a04c]))
              (.leaf 5489 0x20a8c98d6c6f4df1a)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5490 (packHex 0 [
                0x200000,
                0x1dc80ef95b598800548979027b1de2c2036af808020,
                0x11ca726a2719e484bc00028c18200029a20903ef256d654]))
              (.leaf 5491 (packHex 0 [
                0x800000000000be31dcb53a179cfc59,
                0x3ba8ea34c4a2851d42100c0000000000000024c7eb93d6a,
                0x7c98ad4f96c073001ae00c080067423230ac53640f180004,
                0x6830400229f15329a8b92951c0840006cdb67be2f2a25c8a])))
            (.node
              (.leaf 5492 (packHex 0 [
                0x400000,
                0x3222cd169bf78e9beedb945710813300da8087040,
                0x34c4f74e6d9be76da40001461840007d565073c8419f5e6]))
              (.leaf 5493 (packHex 0 [
                0x1800000000014fb94b3c0de16,
                0x745d959df8d78e514c818bfde40300054f18b45a3efd9fd2]))))
          (.node
            (.node
              (.leaf 5494 0x11325ab7fce466cee2)
              (.leaf 5495 (packHex 0 [
                0x30000000000006f0f22022fc1edc0e350,
                0x176f124162811591870401841ba19a1274b97870012c0021,
                0x38502003344c4ba01ac895bd41030004150ddd0e4aacbc5a])))
            (.node
              (.leaf 5496 (packHex 0 [
                0x20,
                0xaeab5335405fd1b3000064620100031c764d1da8d805f2]))
              (.leaf 5497 (packHex 0 [
                0x111349,
                0xf8f075169cd92840102002950281000213670464ddd80a8e])))))
        (.node
          (.node
            (.node
              (.leaf 5498 (packHex 0 [
                0x100000000000015af428dba71,
                0x4cc1afb18c828930b4008e6963820003c6cb65b170ea523a]))
              (.leaf 5499 (packHex 0 [
                0xc00000000000003a716c169943,
                0x413852318a410c806e248c0800317ccf7aed94f4c118000b,
                0x4c40400126d8d3d75fa48f804083000b81bd45275023c692])))
            (.node
              (.leaf 5500 (packHex 0 [
                0x20,
                0x67dda394edcee593000053c201000222af8625880307d6]))
              (.leaf 5501 0x2000231fdae9c8f5b295e)))
          (.node
            (.node
              (.leaf 5502 (packHex 0 [
                0x300000000000d0b76d051b74f9a7c1928,
                0x8fdf19422f42518ac8040be9113748dd8ac66f7401940037,
                0x24502000a915fd3f645ddb90c103000423aee554824a5d6e]))
              (.leaf 5503 (packHex 0 [
                0x800000000000140c8a335846,
                0x904900951dd8950b68091cae38100046f1c8cbb8f31f020])))
            (.node
              (.leaf 5504 (packHex 0 [
                0x1000000000000005fb9502926,
                0x990fdd41bb7384f04b202141e3820009d9c61595311ad7be]))
              (.leaf 5505 (packHex 0 [
                0x1000000000000000129e03,
                0x7c7155f347316e7017e004f1e28100045b750ec6bb0871ee])))))))

/-- Kernel-checked Algorithm 1 certificate for `5442 ≤ b ≤ 5505`. -/
theorem certChunk_085_ok : ∃ node : CertNode, verifyNode node 5442 5505 = true :=
  ⟨certChunk_085, by decide⟩

private def certChunk_086 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5506 0x2d5f5fc8f038ee6b8)
              (.leaf 5507 (packHex 0 [
                0x10000000000000001716ec,
                0xcb47f16e6d8cbfd014e003f1e28100069f55c6968de676fc])))
            (.node
              (.leaf 5508 (packHex 0 [
                0x20,
                0xcd24789a4a43adde000040c2010009cb0f036f1ecedf66]))
              (.leaf 5509 0x43f04accd88a8a7c0)))
          (.node
            (.node
              (.leaf 5510 (packHex 0 [
                0x30000000000088278072fb68dbeb66c12,
                0x528920431344191608040d554f8c0a672d1ff3bc01fc0050,
                0x985020008b06b5ea9a12616cc103002a67c7edac52d9f6d2]))
              (.leaf 5511 (packHex 0 [
                0xa0000000000044c03834a613b0e720,
                0x8d1aad632c46904b561901000000000000000a308425544e,
                0x2035784866c0b08036b78c0c0afbac02dc1b4937e1380013,
                0xdc4060032e020088bc4e7d15c105000203e35c627e3d23ba])))
            (.node
              (.leaf 5512 (packHex 0 [
                0x400000,
                0x7e7adeea1a986112bf9bca611621d241b64ac8040,
                0xbe16220f684d205480001ce1840009ca8a8914061507e2]))
              (.leaf 5513 (packHex 0 [
                0x1c00000000000d7fed74f8d910361b63cdd4ac5,
                0x64e0562422030000000000000061b99ba6faafe55ab0da,
                0xac81c200a3f5182939de39d05ad7d02232b007d001381142,
                0x3aa92f7d78d66933c30001288810005aa5ab942833aaaa,
                0x98208000c8c0806398da775500870002303c906f490cd728])))))
        (.node
          (.node
            (.node
              (.leaf 5514 (packHex 0 [
                0x800000000000039d1be4b19e,
                0x2ab32ef50b186606b203c07238100022cffc4b3eb4b8ed2]))
              (.leaf 5515 0x26f49a3b8d04c17c62))
            (.node
              (.leaf 5516 (packHex 0 [
                0x200000,
                0x1a41dce51277e25fb457d2bbf13e19141554948020,
                0xdc22e41635076b1f00001961820096f170925cbdb9eabc]))
              (.leaf 5517 0x2000389e1b99c8c914ff2)))
          (.node
            (.node
              (.leaf 5518 (packHex 0 [
                0x1000000000000000136af3,
                0xc3191566e34fef032e0115c030100242301f5151009ebb4]))
              (.leaf 5519 0xe1909a897e9fc4502))
            (.node
              (.leaf 5520 (packHex 0 [
                0x140000,
                0x519fbdb4568fcdb967b2223b5c788b280dedac2020,
                0x24c6a76f2155f319bfbd1081aa0095aa181,
                0x813f76bb45b10863f05f00032408080035ae7a1f1405177d,
                0xc82040002d3f9ab508a104038085008859bce6e31619031e]))
              (.leaf 5521 (packHex 0 [
                0x40,
                0x3b517a43a0ee55c1800006d02030002382f7b38aaf2a7be]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5522 (packHex 0 [
                0x200000,
                0x1e78833e471bee1b5f86c709808f803d9787020,
                0x3dc7a0442f812f2980000ac182000306dafa8b985b7850]))
              (.leaf 5523 (packHex 0 [
                0x400000000000000b99d1560d888eb61d9963606140203,
                0x6c6020025ce6d3329ac9d0c181020003a46a7eedb4db729a])))
            (.node
              (.leaf 5524 0x38ac3d01d43bf8f4e)
              (.leaf 5525 (packHex 0 [
                0x9000000000022f1d8608c451a31d1e53d,
                0x68b723437a4507c3880cd8ffc02859d5132bd0f40228005c,
                0x64508000033946c7c0c968db01090003d23b71818e823c66]))))
          (.node
            (.node
              (.leaf 5526 (packHex 0 [
                0x20,
                0x1bb0c49e0cb55b2e3c00083c201000364bbbafbfb8fd11a]))
              (.leaf 5527 (packHex 0 [
                0x20,
                0xe55e1f509d617f404000352201000394758b4b9678462e])))
            (.node
              (.leaf 5528 (packHex 0 [
                0x40000000000000002de214b3fd43514b3dcd6030c00a3,
                0x14502000186aca1cea6defd501020009b2b74446534f8562]))
              (.leaf 5529 (packHex 0 [
                0x60000000000004032126ffd8c24d1,
                0x3a50acae1d420c014f8e8e080158372efe6297f18c400017,
                0xbc404000c05ee0e63e303e40408300026d791085be4bfd40])))))
        (.node
          (.node
            (.node
              (.leaf 5530 (packHex 0 [
                0x200000,
                0xcc262920538a3a0e248dbd6d1501aec1800c88020,
                0x7ae1b12a8e7f23b000001b018200044b51e220095b50ea]))
              (.leaf 5531 0x25d04f3f80557c0b0))
            (.node
              (.leaf 5532 (packHex 0 [
                0x200997,
                0x3d16a11e8a23ea009a00118428300038fca7c92b2367a6e]))
              (.leaf 5533 0x10008acb38c4793747aa6)))
          (.node
            (.node
              (.leaf 5534 0x247734749137778976)
              (.leaf 5535 (packHex 0 [
                0x400000000000000031287a71503399b11323e02740072,
                0x3c50200051b22624e781971c410200053ac84a7c59474088])))
            (.node
              (.leaf 5536 (packHex 0 [
                0x400000,
                0x8fca526db1f002832ca88150d40e1c082e107040,
                0x2096c7d8df9870bb600000fc1840005834cbee5740554b4]))
              (.leaf 5537 (packHex 0 [
                0x80000000000015b01dfedd8d,
                0xae53dbce3b1b8920b2008bcfe3810002c40356eb3cef9518])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5538 (packHex 0 [
                0x20,
                0x33df30947e58a61fec0002f81810002023d1e54174869b6]))
              (.leaf 5539 0x1f35479bf8abd3a868))
            (.node
              (.leaf 5540 (packHex 0 [
                0x40,
                0x1d91ab347a2f8da644000342203000275b99e080358f614]))
              (.leaf 5541 0x1000372ffa2f44e539d2e)))
          (.node
            (.node
              (.leaf 5542 (packHex 0 [
                0x60000000000000edb79d7f10679f5,
                0xcb23f0de18018980d06b0e0800a6e0cbb973dd2be0580011,
                0x4840200043a48d133262b1b48083000398a31266ddf070ce]))
              (.leaf 5543 (packHex 0 [
                0x4000000000000001699cbf1f1d828017c5626060001f8,
                0x68602000c55ebf10dd83ca8d41020005e23e7d9ccc2ac3f0])))
            (.node
              (.leaf 5544 (packHex 0 [
                0x80000000000002,
                0x39bbb9502b7d6a40ceef3ba1dc2150159410e0c6fb37a57e,
                0xbc707fc833803f0009e28a08006eab1f26d060f90d580002,
                0x4030400016c1a1bc66ea69c200840003283bc45db76154b6]))
              (.leaf 5545 0x100034b86f9a9b4e4cc32))))
        (.node
          (.node
            (.node
              (.leaf 5546 (packHex 0 [
                0x800000000000089db6517704,
                0xafeb86ff3f3187c08de05fdc4381000b96114a98b95eeab6]))
              (.leaf 5547 (packHex 0 [
                0x6000000000001f522eb724a09a686,
                0x7801e20a21827481c60f0e0802a1945ece2f73635318001d,
                0x84020008ce8eaa3f4a8b525c1030002e8076ac7ca77457a])))
            (.node
              (.leaf 5548 (packHex 0 [
                0x20291a,
                0x6ba6123b45a12ca00a400136628300047d0403cc18f94060]))
              (.leaf 5549 0x20003f689efdcb7d39d1e)))
          (.node
            (.node
              (.leaf 5550 (packHex 0 [
                0x2000000000000ae7f1bed50511a9f9ee299e2c5,
                0xa877f072efc20380000000000000f046f9ca8513b4343358,
                0x5d85004cc0226a4386000000000000000101f1cfd25db694,
                0xc94799018800527028500a4fdcb0a6cb046cef800062b102,
                0xcbaf55f37d9112077000076061000419974d835b33dc8,
                0x78208000d44b0cedb22af795008800078c6bf51f536da09e]))
              (.leaf 5551 (packHex 0 [
                0x10000000000000001c8e86,
                0x8fe05b9d18edbb701ce006c043010002776e0282f47f1d8a])))
            (.node
              (.leaf 5552 (packHex 0 [
                0x20,
                0x10040d96bfb45bc98c000af6201003f8b655fd3b5adea6a]))
              (.leaf 5553 0x1c79bf9ab3c9c0510e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5554 0x1000fe99ddbb64463c5f8)
              (.leaf 5555 (packHex 0 [
                0x200000,
                0x9a61776117c24e40385d8d50ce0dbc07d1fc7020,
                0x29197847cf5e32d0bc0000f61820003b034b26adb4456ee])))
            (.node
              (.leaf 5556 (packHex 0 [
                0x600000000000044152b5569ca669f,
                0xe6a26aba1b81e08122820e08017869e1e5d015eed4500015,
                0x90402000d57f1d131ca1151e008300067fcf690d2c14721a]))
              (.leaf 5557 0x10004acf6a29eb0bc1df2)))
          (.node
            (.node
              (.leaf 5558 (packHex 0 [
                0x20,
                0x6bd37a5782aaa6bf00003322010002bd8987d01cd396da]))
              (.leaf 5559 (packHex 0 [
                0x108d7e,
                0xff2e8ce385f516e00c6001a5a2810014082af28d8ab8604e])))
            (.node
              (.leaf 5560 (packHex 0 [
                0x100000000000000033860d,
                0x5c64babe7705d5d023c009a503010002f02dafbebc8b6934]))
              (.leaf 5561 0x16c1cd48827f4ed25e))))
        (.node
          (.node
            (.node
              (.leaf 5562 (packHex 0 [
                0x101b39,
                0x899ee8af2037aa800a00012ba281000ccccf91e3e14cbc56]))
              (.leaf 5563 0x59bee3e4abb2945c2))
            (.node
              (.leaf 5564 (packHex 0 [
                0x4a2392c958576661a3af402a40080,
                0x3c50200046a14fdbd8ba4a63810200041fdce7b15cd2523e]))
              (.leaf 5565 (packHex 0 [
                0xc000000000000000d16555569c81e4ef1edee04040102,
                0x30608000fa0233d8ead319a641080002c72e4d7decb10b22]))))
          (.node
            (.node
              (.leaf 5566 0x9062bde1c8327071c)
              (.leaf 5567 (packHex 0 [
                0x1000000000000005ef773e,
                0xe155ac48ad4093303b20164b63010003681000139aaf7826])))
            (.node
              (.leaf 5568 (packHex 0 [
                0x60000000000168ce48,
                0x30b6a57416099f2edd321633b447328c80a0000000000000,
                0x3ae9fcd9a7c2b12d3ebc5da15014a809baf8e114ace1806d,
                0x9c4f70a3260042000aa30a0c01f0873036e060329c780005,
                0xd0306002abb9a041e548e1af41060002e102797ba5771540]))
              (.leaf 5569 0xacd05eb61afe8cbc6))))))

/-- Kernel-checked Algorithm 1 certificate for `5506 ≤ b ≤ 5569`. -/
theorem certChunk_086_ok : ∃ node : CertNode, verifyNode node 5506 5569 = true :=
  ⟨certChunk_086, by decide⟩

end Papers.arxiv_2406_06191
