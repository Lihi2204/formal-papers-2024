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
# Algorithm 1 Kernel-Checked Certificate Part 03 (`258 ≤ b ≤ 449`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`258 ≤ b ≤ 449`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_004 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 258 (packHex 0 [
                0x1c0000000,
                0x29f1525b3fbaa021cdd4250ec0a0ac0dfe0ccc6c5860,
                0x956f446ae0fdc00c4fd69108c0804033208,
                0x90abd1d59c8aa14c469e09c074049800cc390100107a0035,
                0xe4b5b364c980150001978c100018eb390cbef806d8180001,
                0x94408000a560d274a0734cc44107000533a1652e035825d2]))
              (.leaf 259 (packHex 0 [
                0xc000000000002e333bffedb77aed0412f65640989d0c,
                0x3c0a3da2582044c09f96b7e223464b20280160002bf87020,
                0xb6e50c3a4f64aba2800002e1830007b1c80a4a5c187ede])))
            (.node
              (.leaf 260 (packHex 0 [
                0x2000000000000,
                0xdc13afa993455393adb0469ba0585f88160825772c700000,
                0x29b264ec70435a47b5ef57c8560552028f2e50c0,
                0xd6473b2892b5f5fff0d5704e038000cdd4,
                0x81408e8c211c62acad94c0c04402480040a8e24014233f81,
                0xa33c326cf8000c0000a28a280bf5b58dacb8255114300000,
                0xcc312005913e0025ab5f8ff181110002ca4f01c20c038d2e]))
              (.leaf 261 (packHex 0 [
                0x600000,
                0x9e403c7708ea457af0abca70be0c2806615ca080,
                0x2d7fb82cd194f2124000011e20700094424dcc85b1d2eda]))))
          (.node
            (.node
              (.leaf 262 (packHex 0 [
                0x200000,
                0x22664e3f8504b9aec5126530a00988044304a020,
                0x4c3d59f8fbc1ec34200000ea20200033a3d885cb71e7a4c]))
              (.leaf 263 (packHex 0 [
                0x3000000000000008007c8d7f5f3b91dfa,
                0x62ef0900844035ad4904003026a916d411fa778400ac000d,
                0x24604001ea7e9a0190ecd14ec103000420bf66ca3af68c7a])))
            (.node
              (.leaf 264 (packHex 0 [
                0x2400000000000751789d6c7f83f3c57d3c0dc40a0a,
                0xf0e460d3bc058800000000000009b9e34552103d8cc851f0,
                0x370ae0ac8053984a0e000000000000000936bae8031042ab,
                0x40792a0ac08200210110182ec25022f4e34db845b00a8062,
                0xd071c28002d2fded9afe71bc5b002500029218280098b,
                0x499c2b17672fdd0000408814007474fed643870a1b280000,
                0x6430a003c26d3048e8839a77408900021a93b08619fd178c]))
              (.leaf 265 (packHex 0 [
                0x400000,
                0x7e7d5fcb82a2c1892692a30900844035c749040,
                0x289d612249741e93cc0000d0205000228a3f3486f5874be])))))
        (.node
          (.node
            (.node
              (.leaf 266 (packHex 0 [
                0x180000000,
                0x41432f677ace324952207520c098a30cfa0b4b085850,
                0x9bffe0e59debb2bbca42b074061c020898,
                0x9080de60786fe5821212f2405002e0005db8e0c0074e095c,
                0x578d2803c7000a8000870a0c00ef4adfa0a3a6f231480000,
                0x60306000eafd2bc2b1f895f840860009b4e291571e6dc7a0]))
              (.leaf 267 (packHex 0 [
                0x280000000000032012fd9,
                0x65f51cb197531efb81211e15741072e8b080000000000000,
                0xccf628417c9635dddab060a807e001f31900c00b7a2af3,
                0x205dcfc66400170001d90c0c009abb7066f6dcd47bc80000,
                0xe0406000e7bdc1f9203f837e40850004ceae359633840bb4])))
            (.node
              (.leaf 268 (packHex 0 [
                0x1000000000001,
                0x99dd79b2028d33d0fa47410540c8ee15ea1b08fe602002ee,
                0xd7fa73771e4acb00038000342284000eb2293c8c0d82f2a2]))
              (.leaf 269 (packHex 0 [
                0x80000000000002c4d,
                0x67c7a407161640d406fb0e20f9c09ae20a0c082b85cf795e,
                0xdbebdd64068040800a568e140284d640d5331086df480002,
                0xc040a003874be9c0343472cd8109000203d04543d757097c]))))
          (.node
            (.node
              (.leaf 270 (packHex 0 [
                0x14000000000062e7d4af900e,
                0x4ca03c56c7aba40d0fb179c1e9cec6040000000000000017,
                0x52e27dbea32833e85ea7084076402c9ec906016de60a4b7f,
                0x4a8971d40440250004108e0800311555301cccd4c6e00001,
                0x78404000515d86e0bd73f3c980850002dbd3424b5c8a4b2e]))
              (.leaf 271 (packHex 0 [
                0x1004ab,
                0x50b57e275989eea006a00096e301000581674fd78e590da6])))
            (.node
              (.leaf 272 (packHex 0 [
                0xb000000000028c4a6979537c87f,
                0x33cbb41eb0323c859c0707d71828000000000001542e53c,
                0x6166922d3f6d48ebc0888509b406f59c5890000000000000,
                0x12edc57fb35ac94a1b7cc1f09208640371c8910000000000,
                0x6cc50b2b3bbef0193f3060a0074001b46901c41a3a,
                0x1372e58afdb3980b0064000d801c3000c157214265c3438,
                0x9b002b000357183002728a34461098dd27800120000d3143,
                0x50211539b177aefc400001a0618005c261faf94b04c7b,
                0x7820c002c527582c5c239b92808b000f32f2de1a462158ba]))
              (.leaf 273 (packHex 0 [
                0x180000000,
                0x261affc8f7c9ff147844affec0a0ac0de80caa5c5850,
                0x1a25470475229ed648824b0780678023c64,
                0x9080dcac9d006f181f3890c0540300006508e0c00488697b,
                0x6a4c4b85bf800b00008e8a0c0046f3ee8f0e97a699780000,
                0x643060005443dba468a15b6240860002bae2f7d9e82fa83e]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 274 (packHex 0 [
                0x180000000000f1d4aa6c7eec3a33e6b46c0b7c0e92e1e,
                0xb22f6924604784d047276189909e1e203e028c0079c88060,
                0x1868ff3fa9b075fb4c00004e186000b6172085f90f2b61a]))
              (.leaf 275 (packHex 0 [
                0x1c0000000,
                0x7174a4a3c5c5aaf1a4e53b4240888509b806f8ce5860,
                0x5bcc636a787edb6b9a80307005dc01e548,
                0x90a1dc768f8eb2aa889537406003880083f0e1001011c53c,
                0x877d2c70a8801100011f0a1000689b6ba8a19f35ede00001,
                0x3840800502405ba17ca5d51301070002eae523c4e194c7ea])))
            (.node
              (.leaf 276 (packHex 0 [
                0x400000000000002d9,
                0x80ef6dbc742b99d6db6b0a60a0c04a458a060b50f0f2e621,
                0x1bd8dc1405002e8005f38e08002d454712881afe05200001,
                0xe840400042ab4654246c9a7c808400027885cf06daba0d12]))
              (.leaf 277 (packHex 0 [
                0x18000000000111b5202886ae633f,
                0xddc8baecbc0e11c1c0e28ce366060006ccfb2153c3c764aa]))))
          (.node
            (.node
              (.leaf 278 (packHex 0 [
                0x2800000000000701a3b47,
                0xea783a73b317ce1181212416401179ecb080000000000000,
                0x8b793911239aeff431eb60ac0818020b3100c0077f4ee4,
                0x5dd26d330780178001e90c0c0011c30d542d1c14f4080000,
                0xe44060005f08230b1d61ce2e4085004d25e713de1b7a2afe]))
              (.leaf 279 (packHex 0 [
                0x50,
                0x9915d0178503e5feb6e7a5b0cc0d84079dbc,
                0xa091e278b5a30b474a972740800570010d2900c00313eccd,
                0x7441b40c0480118001290c0c0073cbddbbea49a822600000,
                0xa4306002c875e8fd8179b7d2c085000a1b8c76bcebafc7f8])))
            (.node
              (.leaf 280 (packHex 0 [
                0x1c0000000,
                0x50394c217d17cd966939d37f40a0a70d6c0bf2b45860,
                0x4e3641e254c173bf2fb11708a07bc0301b8,
                0x90ae37b8ba573af488a34c8070047000c1b1010002f0c79c,
                0x393666df8b00148001858c100071c512b44b39e29c080001,
                0x8840800110965217dcc18d64810700020e3a98511bf9edba]))
              (.leaf 281 (packHex 0 [
                0x103bb4c09,
                0x185b8d196a9d01500c000193e3830025d3d2a5ce0ec7c33e])))))
        (.node
          (.node
            (.node
              (.leaf 282 (packHex 0 [
                0x28000000000002f754206,
                0x81bb3521f240664f81211814e40fba1cb080000000000000,
                0xc0596f6b6918a5fe0b8da0a407b001e0a100c008c7a911,
                0xc1d724c1b980168001cb0c0c00112d4c53874c6b65c00000,
                0xd8306000e043e103576ec0acc0850004170c6d5bb27bf368]))
              (.leaf 283 (packHex 0 [
                0x200000,
                0x197eff0294c80c029b030df0ac0a90050e34a020,
                0x10d70486cb73dcce100000fe20200021b1221fd0725bf40])))
            (.node
              (.leaf 284 (packHex 0 [
                0x400000,
                0x13cb2eab0321ee08de759106805440194ec9040,
                0x28a4d3880309d154c400008e2050002de1112c02ad8535c]))
              (.leaf 285 (packHex 0 [
                0x12000000001798b9fe26254f5194a62,
                0x59a8ce902809cf11d79464dc9347800000000000769136bb,
                0x348c2707be6ca2f281211e1594109984b180000000000000,
                0x795f9299e86b632ad10320a807e001f5a902400709e54c,
                0x520ae3b79d80170001d98c2400ad2b2807d3e08f48a80000,
                0xdc412001f1c5418beceae9020092182178718394ca852aca]))))
          (.node
            (.node
              (.leaf 286 (packHex 0 [
                0xc000000000000463afa28fc41b5b1ef72b9740888209,
                0x7806ae0858201979479be7bf6e1b5ca02201280020e47020,
                0x94551c1000af6270000002818300060c4a0b1e5f9124f2]))
              (.leaf 287 (packHex 0 [
                0x38000000000018e1c4e55e4e297729ef,
                0x9230b816180207820cd08b0c00000000000002d4895cbb22,
                0x458348043f6e134123807e27141632c220ae403356f52fb0,
                0xf80a3001e522020019eb1b4078f934f027002d0003a5182,
                0xef7096b36f3364ff10000380810007b4462af10db04ee,
                0xf82060000352d0190bb1c56fc0870003b7c32391f0793576])))
            (.node
              (.leaf 288 (packHex 0 [
                0xd00000000003263c1851674d67ce4c39055bf0303a05,
                0x4d86670098300000000000016cd94b6b56b8d647e13cd9c4,
                0x908c0a7a07e84858b000000000000036cb3c9ee899d8d66,
                0xd6cdfb0a80a5804e210a14000000000000003e026a68cd07,
                0x8629966aae0cc0a380303f122671e8d62e51add4910c880f,
                0x80a1001dcb20400cb96c5dc5601abfbde012009e00126638,
                0x70080d530f0aef583fc44004e0005ae307000c69c0c6567c,
                0x19f1a200260001c0287001bbf742d83221a8372000045103,
                0x800e2abd1b0aec6a50ff00000a861c00860bc237d5c6b6de,
                0xa020e000fa1e0efd3c90a072c08d00058206f89681eeffc6]))
              (.leaf 289 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 290 (packHex 0 [
                0x300000000,
                0x273b4225fafa2b34e9630c47c0908c0a8407f3fe58a0,
                0x1d1d1d67e284479940ea5306605200183c4,
                0x91001a781fe7d7d9f48cabc04802800049d8e1c0320784d7,
                0x9b79766c2500098000708a1c00a67def2063e6d746900000,
                0x5430e0005ce2983920d68920808d0006d711b6b6ea415946]))
              (.leaf 291 (packHex 0 [
                0x1c0000000,
                0x149baeb1a62cb7da157d0f635c0b0c1105e10a1085860,
                0xa7fd0f2b232d6bb2ee03b509a092c03fcec,
                0x90b394bf40724b7f8f5fbc007c052000f4d1010009adff4f,
                0xe119fa25980170001d58c100056302e6fe034aa52180001,
                0xc04080008438e4b99efdbd494107000ac14931355511d0f2])))
            (.node
              (.leaf 292 (packHex 0 [
                0x1800000000003dd0bff1aca5add981b72b9cac0c8ee15,
                0xea1b075a6046fbd37d2dbef0bfd541203402080053707060,
                0x35759aa42e5684b35c0000401860002ce4ba3b77bd80574]))
              (.leaf 293 (packHex 0 [
                0xc00000,
                0x1101f6ab9841227348d5bb05604000100b08120,
                0xfde2ddffff098e7540000701910005d4609168dad9ff1c]))))
          (.node
            (.node
              (.leaf 294 (packHex 0 [
                0x2800000000004ce3a528b,
                0x8d6beaba30f4bca78181d02a7c335634c080000000000000,
                0x2b9ae3872ffd7069aed47a0f80d9004d4a120c07b1efa77,
                0x8498e128f800228003a28c0800b0dda0ebb345da00180001,
                0x5c40400373ca920247673236408500022ea724ff5d101b52]))
              (.leaf 295 (packHex 0 [
                0xc00000000001b85e8fd83653614bfea6030b40c0e214,
                0x6017f3a858209fcf377c108b41b2f1203201f0004cec7020,
                0x1e5dfd4e23e09ec32c00003c1830002001c8de21e6236be])))
            (.node
              (.leaf 296 (packHex 0 [
                0x50000000000008ec9a2b1,
                0xe2006bd78bdde66581618220b4213440b100000000000000,
                0x11d09268990c62a14d68360d80b000368792180e4ec6e08,
                0xc3e1074e19001d8002cc0c140069c110c6df2cf01fe00001,
                0x2440c001f60ddc20402096be408a00043fa0bdf4ca08a132]))
              (.leaf 297 (packHex 0 [
                0x1000000000002700f86f41f3f7b8ee54142ebc0c,
                0x8eb159a1a666460300000000000000066ed27736e83e5cc4,
                0x20e305a04580125f880400464c29bfe68fae7d58006c0006,
                0x6450400104680d6c13f207084104000bc2976f68f435eeec])))))
        (.node
          (.node
            (.node
              (.leaf 298 (packHex 0 [
                0x200ae9,
                0xab638381553e39e0082000d3a303000235cbbc51a2199c48]))
              (.leaf 299 (packHex 0 [
                0x380000000001c8befdc016dd7dcda33bb19e681b22835f04,
                0xc678cc0c00000000000015dad250d193ca430f7474f61a41,
                0xc2010429141400000000000000051dbd3f0d1887f39da06c,
                0x1400ea00375d202005374a068fb590df083003d0005e4182,
                0x36dff5a0326d795dff00005008100040425269f7e7d978,
                0x182060001f70f531d6fbd1f480870013f09554119e821bfc])))
            (.node
              (.leaf 300 (packHex 0 [
                0x300000000,
                0x17094782ea8eb368306021babbc0e1221cfa2b0e6c60a0,
                0x29b86f7b4c861b2748f6d470bc0bec062ebc,
                0xa1180d58b01d9223844ed2407804e800e34101801174a338,
                0xb98c37d37900100001050a180025ee141d8706a494900000,
                0x9430c00117335355d4007934c08c00101f4d0411d58e0352]))
              (.leaf 301 (packHex 0 [
                0x186171fa1,
                0xb0bcae53d56101800e800225238400030296b445e1ec8d34]))))
          (.node
            (.node
              (.leaf 302 (packHex 0 [
                0x2c0423fb3c8e6a116b93403e029c007e248020,
                0x2f8fed95a36b2dc77c00004e18200029bc3128ed33d4b8e]))
              (.leaf 303 (packHex 0 [
                0x28000000000002f9c34b1,
                0xa1deb4bebf0fcc4f8121241644117df8b080000000000000,
                0x31a01cb002dcf909e40760ac0818020a1100c00accffb6,
                0xdc6f302f880178001e68c0c0012e6853f88cb0a3ef80000,
                0xe03060015c73273b87f6ada80085000c08d90b2de8f29686])))
            (.node
              (.leaf 304 (packHex 0 [
                0x1000000000003c6b84abe8508cc96f9591a8ec0d,
                0x10318c22122f8603000000000000000cd2229b56e44f923a,
                0x8dfb06204cc015c4480400225e3fbf4da8b2849000740007,
                0x2450400009793ed6f9749a0241040010ca20328a42888b50]))
              (.leaf 305 (packHex 0 [
                0xc00000000000037f6c5842b4970ff02212bd61e42228168,
                0x51414000000000000001bb5b33257ee5d9b6c62d4168113,
                0x488a2020041e60fe4fc7e9c611b004500074e181802222,
                0x575b98b107b65300005e080c00344fc0771de6de78680000,
                0x4c30600235e231bb5d33c4e30086000201f55df20e05eb2e]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 306 (packHex 0 [
                0xb00000000003a05975c04193fbc,
                0xb0ee8cf70103441c64f888e0418280000000000014350607,
                0xad7ab2c7c9a8ee0840908f0aca084db65890000000000000,
                0x2f2108566871fa4d1908f6f09c09380407a4910000000000,
                0x1f63a6af95f18af3fabf260a807e001f4a901c67ae0,
                0xe1c930e3a0079e80b806b000f2f1c3001387d0b86df3a127,
                0x9f002e0003af183000a36c302e66ce827b500130000e4143,
                0x66cfd4c5efc38e6c7000001b861800e787de9f0eb7b29a,
                0xf820c001ed186e33c4571f97808b001814c3bf9b7ae514ba]))
              (.leaf 307 (packHex 0 [
                0x200000,
                0xd14673c76579aab7be165f09608c403b4709020,
                0x6841930698c7b150d00000d8202000214107e3c3f643f7e])))
            (.node
              (.leaf 308 (packHex 0 [
                0x380000000000596d4a3f73858e3dc6e7,
                0xe99558181d22a88336ee0c0c00000000000008d5378afa2c,
                0xedc4713cb4b216c16f00b9301416d5183bc14db4c2451288,
                0x1180c50029ac202001e9410c8aeede86f6200350004b0182,
                0xad3e284d325a404d30000438810003210488cb5d08758,
                0xa820800408c86babcc74f1e94087000dad59bd308133a6c8]))
              (.leaf 309 (packHex 0 [
                0x300432,
                0x7a558c831d9012c005c0007943050009d5fde43eac9ad14e]))))
          (.node
            (.node
              (.leaf 310 (packHex 0 [
                0xc000000000001f148387a543fd5bcb44a32cc0989b0c,
                0x809f4be582034ab524f6f9306c81c2028015c002ab87020,
                0x7f2bc4439ac14f95c00002c183000cb9349183f4b4fa4e]))
              (.leaf 311 (packHex 0 [
                0x200000,
                0x3aab1263fe63cf4d8fb8505c04840139908020,
                0x24bfa94624e83499c00007c20200025d60e1c25ab6683a])))
            (.node
              (.leaf 312 (packHex 0 [
                0x140000000000b915d9229e6b15995c,
                0xc73890da068818c5a1081fd30480000000000035dd21c191,
                0x63ea71370a586388509b806f9f2508000000000000008a8e,
                0xff53239ba633e685e308807a402f2c090fda1467dc7e2606,
                0x58a00c08c0600013ef90180d422d243765e518dac009004b,
                0x86c1c28001848a6d14698c5681001d0001c71428009cf,
                0xabf4168808192c0000300814004a55ccec77cb526da80000,
                0x5030a002d0721898b4155b12808a00091b0423f83a494cda]))
              (.leaf 313 (packHex 0 [
                0x10000000000000086bcf9842e,
                0x4afd97bf0e81853050e0258d0502000321711bca8376be36])))))
        (.node
          (.node
            (.node
              (.leaf 314 (packHex 0 [
                0x600000000000009aa568256b0ed62a852,
                0x20310de0f20093058a08027acd9737d0fd2cf57401000019,
                0x806060007a3e712669799a2d4107001756534c82209aac2e]))
              (.leaf 315 (packHex 0 [
                0x24000000000012fa7189ac75e181182e76bb440b0c,
                0x1107010bf365880000000000000576618209d8b825295a23,
                0xe10be0c34066b8ca0e000000000000001b99efc3423f5ff8,
                0xe583660bc0908027611018537c3467e914582503680b806b,
                0xf181c28015d78e157f4a3e78ce00270002e41828014a9,
                0xfb5295f19061370000468814003643784ecba8f494500000,
                0x6c30a002a00c4c3c29745146c089000ac4ddb24989876ea6])))
            (.node
              (.leaf 316 (packHex 0 [
                0x80000000000001551,
                0x4d18541f8b1584b437db0da0ec408d24ca0c10ba7853b56a,
                0x4e00637c06403e0009940e1400fd8c84361de1cb6e780002,
                0x9840a00650434f53486e098801090004f2ea3e12cd0eb876]))
              (.leaf 317 (packHex 0 [
                0x600f5e,
                0x4f7b934c2b2dc16007a000bda30a00021771abde4c4d359a]))))
          (.node
            (.node
              (.leaf 318 (packHex 0 [
                0x90000000000af4bf0c32c0092c8c059127deb03e5208980e,
                0x4f0a1820000000000001a6afd3ea4bc2a49f5a21356c0989,
                0x80bc00991a058700000000000001c4d676e7f2a32d4d5ee5,
                0x7b08c080803331490d626e0ba75ae4090b61140800578011,
                0x1e10140999487de2277d45003801e0002dc8c140138c641f,
                0x6fb431dde4000a00007a0a14001d780a8e14372549980000,
                0xa03080018a4d3c7e599b12078109002014ce50899853dd8e]))
              (.leaf 319 (packHex 0 [
                0x200000,
                0x14e60a58a2a857690988705604080104f88020,
                0xe90ec6cf9900e3f6800007018204377baa3e3c16354ed4])))
            (.node
              (.leaf 320 (packHex 0 [
                0x2000000000002,
                0xc654c8a0af8d5583b8c241d3a064798b4a0e358d30700000,
                0x929ef06f11c360246738e5c86a071c04256c50c0,
                0x711c8977164213e8edae705c04780135b8,
                0x814072cfaf5d4540be2c6d805002d0005a58e240056ff7ca,
                0x597bce0546800e0000d28a2400315e64c527ebaf25980000,
                0xf44120040c4c4977306db161c1100003f7f684616c5d7dc6]))
              (.leaf 321 (packHex 0 [
                0x1c0000000,
                0x2c6421afd296f6e76fb82f5a40908e0aaa08235a5860,
                0x2a8b9c4aa6851fd07b8dbf0760654022808,
                0x90a34fb219c5a7d3989637c06403c0009240e10009ac7fab,
                0xf63fb16eca00118001360a10000d62a3d69957f48fa80001,
                0x4840800117b753d9372fdd4dc1070005965fc80d8dcf655e])))))))

/-- Kernel-checked Algorithm 1 certificate for `258 ≤ b ≤ 321`. -/
theorem certChunk_004_ok : ∃ node : CertNode, verifyNode node 258 321 = true :=
  ⟨certChunk_004, by decide⟩

private def certChunk_005 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 322 (packHex 0 [
                0x3800000000007853838fee2282a2efae7a2138171aa25b02,
                0xa0d28b0c0000000000000533b278f1306dd196f44ba21501,
                0x4a809ba994140000000000000004171c831400172bd9231c,
                0x1080b500240320200240791db5d99285907003100042a182,
                0x3e171dd60ddd919b6600003d8810005460e9b8a0c16aeb,
                0x80208000ae5fb18489ea2afa40870054dad5c2593ca21f84]))
              (.leaf 323 (packHex 0 [
                0xd00000000004,
                0x71a5e72563f47565a9bdd12fd034400615880cbd98300000,
                0x43de4f2dc0781d29a7c84c0c098990be209c10c5,
                0x8b0000000000002ee70e2abda3b0a71a06dc830b80b9c05e,
                0x8dca1400000000000000681eef06adccd128eef2260dc0b5,
                0x8039491224000000000000000662a52f5211fc8745ab4c10,
                0x80b10022b52040222170879ce61c05a9901300ac00150638,
                0x7003c5392cf6e121a374c005400065e3070007d951c932b3,
                0xadf26600280001ee28700036983192db086bc3e00004a103,
                0x80123c7cc7e38ed3a7c100000b061c009a9d76a61d676938,
                0x7820e001d4df4334d3e3578f808d0002c939f4be8ae0a844])))
            (.node
              (.leaf 324 0)
              (.leaf 325 (packHex 0 [
                0x300000000,
                0x3b8c1676ab9d6662228f99a440989a0bec09cdee58a0,
                0x4c8fa73e33dff47d1c2ca706e05ac01cc2c,
                0x91009819be0bde78003ec6c04c02b0005458e1c00e5f2a09,
                0xeea9790650800a00007b8a1c00aeb95aaedefb96c5d80000,
                0x5830e000a98f03dc7dc0034ac08d00089e760a735b80d39e]))))
          (.node
            (.node
              (.leaf 326 (packHex 0 [
                0x1c0000000,
                0x188d3d897699b0980d0189f4d40b8d612fc1549725860,
                0x303102204b360f3fb556f790aa0a6404ea2c,
                0x90a53e053b8a6c2a894065008405b0012279010009999ab0,
                0xb324f8af4980188002188c100094627cff6a94391f580001,
                0xec4080054cc3903f364a8967810700058886ff87f7f89ce4]))
              (.leaf 327 (packHex 0 [
                0x380000,
                0x52609e8dde160c46125240e788f0ac8084a4a5060,
                0x18c76d6345099db233ce6307806640230a0,
                0x90ac0d0a8d3dee6c30897b406403c8009418e10001680cf0,
                0x7bc040459580120001388a10047b7a9dc3f9d90479880001,
                0x4840800139d15e0892d10b43c1070002a28c16041e52443e])))
            (.node
              (.leaf 328 (packHex 0 [
                0x2000000000006,
                0xae4492051c41cbd3a91db94460647b0b7d0e9fde2c700000,
                0x72f8f72f65cfbbc47dd181f86b0738043ff450c0,
                0x98fbe2f7bdd6d15761c8305e0488013c28,
                0x8140efff43d0b9c2be066e405002d8005bd8e2402c56db3d,
                0xb99349f122000e0000d58a24005fc95381af78f280180000,
                0xf831200433a1e976b16da5a4c1100004e48e1d02dba7310e]))
              (.leaf 329 (packHex 0 [
                0xc0000000000317f3858b9831634f950faca0c0c8f016,
                0x301b9a1858234a4fb9fca8619d3ce96034020c00540c7020,
                0x1ca10f0e3d5288f1f40000401830006eff986b88385ea7a])))))
        (.node
          (.node
            (.node
              (.leaf 330 (packHex 0 [
                0x20000000000001e6a5f3231a2fb707f0616ccc0989,
                0xb0c0e09fdcc58700000000000000e940b42683ebef202901,
                0xd109008340351fc90de07c1496d918871eccb40840598011,
                0xa7101405c40648778e3636cd8801e8002ee8c14009438f3c,
                0x5702b7aadb800a00007c8a100004a7f82e2f83fb4a280000,
                0xa430a0047a08fc2b2fce07c24108000378274c895ddcfc2e]))
              (.leaf 331 (packHex 0 [
                0x8000000000000014738927fc,
                0xaa8c9f7d6f6583a031401074a4810002bd9d4b8ce9bb175e])))
            (.node
              (.leaf 332 (packHex 0 [
                0x8000000000000125c,
                0x2a940c77da3f2e87eebd0e00f48095840a0cd1859c8d992f,
                0xf8e4d1ac06803f8009fb0e14018b4aa770051ea769580002,
                0xa840a00077f7df478b8c37a681090003e4956f7e2f163434]))
              (.leaf 333 (packHex 0 [
                0x240000000000063cdaedd1082c2eefbf82fe7c0b0c,
                0x811301208e45880000000000000fc683de9b529df03e8a78,
                0x610c40cb006d99ca0e00000000000000275d7900bd30f501,
                0x2d99e60c00958029a110182954942558d0d0ac7f380b806e,
                0xfcf1c2802ce86d8cfe8127679f00280003001828010b7,
                0xbce09f5c8bb73b000048881400e7d0d6ca841f749b200000,
                0x6c30a001ab5b339296698c7b40890004cf483aef4c70b65e]))))
          (.node
            (.node
              (.leaf 334 (packHex 0 [
                0x9a1d697a,
                0xcda3842001f40220172004aa8401000f3f293db67db43f50]))
              (.leaf 335 (packHex 0 [
                0x300000,
                0x14c17a4331f7c540ddd1439d8900ae80872fa5050,
                0x3c3f3aeca83acd66a52230680544019630,
                0x8080389115aac2af3dcddf404c0288004c40e0c0127d250b,
                0x829329ce4400098000728a0c0034d6beb8d27f4b20580000,
                0x5430600090942946c6ec649540860002bbe8df8d95a940fe])))
            (.node
              (.leaf 336 (packHex 0 [
                0x280000000001d4d5c0d2a6ea582d9739f6cedc0d910,
                0x1a6a24e586609000000000000dd3ccc4b1cb28448e2db2cd,
                0xd11614a00f66c8a10000000000000018eb63a53ecc5a73b6,
                0xc1a5e11c1018066dd121c00000000000000056b6b56e8b12,
                0x1ad76abfc1200c9002af02030285522d3f552d9ac987004e,
                0x8f6182802c77fbad02a7b0a6c9001e0001de142802e4d,
                0x57410f6f6ef3f0000318814007ba79b4eb75a1a9d000000,
                0x5030a007c2d6edf189aad984408a00ba6be6908f135804e6]))
              (.leaf 337 (packHex 0 [
                0x10000000000002f4db5a7a22c,
                0x9fb769db514c8960b880947505020033c09f84383176b8e6]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 338 (packHex 0 [
                0x600000000000001376f4625a7e7556b02,
                0x5f8b082072802a454908000bdd3a68d31a0d008c0098000b,
                0x105080020408307ebda3d89e810700067b454795720d7f10]))
              (.leaf 339 (packHex 0 [
                0x3000000000000001facabfc300f57472d,
                0x775b07a06880243b490400404495d87139b7fd9400900009,
                0xf8504007706f7465e6935a1341030002c7d1d298653fc05e])))
            (.node
              (.leaf 340 (packHex 0 [
                0x6000000000000189fe31714e6cc8f4643,
                0x68cd0c00c68069a20a0801ae4e00ec9c569d62cc00e00014,
                0x5c6080012e0ab28a607c80500107000e47099a8d491c0a9c]))
              (.leaf 341 (packHex 0 [
                0x600000,
                0x2f56f477bae3b2cab06a505003b800e2c88080,
                0x4b1ebd458962636b7c00006818800023c3b63a8a4a7e25a]))))
          (.node
            (.node
              (.leaf 342 (packHex 0 [
                0xb0000000000591fbf234552ba8a,
                0x21cf47437503847470d8a4bda182800000000000737753d9,
                0xff1e86e9b654cfacc0989a0bee09cf7a5890000000000000,
                0x14ebcf7eb5f5464da3e7c970a60a1404ac7c910000000000,
                0x9dffa8b3a43710343942e0b40888023a0101c307de,
                0x80a24e9494236680c00730010f81c30054de742d7452e3a6,
                0xbd003000040a1830006f4ee626e5c94b4a600140000f6143,
                0x3060947af363f3895600001d0618009825b1bfa2367b8f,
                0x8820c0046cdc1b5a9d34c28dc08b0005b29382b21805d676]))
              (.leaf 343 (packHex 0 [
                0x200000,
                0x1953e6e2564a6d0cb43ac1f0a60a2004b66c9020,
                0x72390fcfff43dac00000f020200c5e4de9b8b59c6cde0])))
            (.node
              (.leaf 344 (packHex 0 [
                0x40000000000000866,
                0xd88a39788f35056e4930c00c68069960a062c646dabffc6,
                0x5f347f9005c0360007ad0e0800262c7d4d54829fc5780002,
                0x38404000f8df0101bdc4d1c340840013efaf55ae6867ce52]))
              (.leaf 345 (packHex 0 [
                0x400000000000000e0,
                0x9ffca47b217872cf2c309608c803b6549060712088b0bbb,
                0x519c563c04c0298004fc0e0801f76fde567e0b54ee300001,
                0xac4040009b6894abb5819d100084000269dc62b7d3c2996a])))))
        (.node
          (.node
            (.node
              (.leaf 346 (packHex 0 [
                0x80000000000003beaf78cb2d549d1ee6b,
                0x538510212a00cfc20a0c0000000000000002c967912fb658,
                0x72df2866074049800cc00e14018cb4899a50dba705b80003,
                0x2040a001f2722012816cf01cc10900049ab18e1411c95fce]))
              (.leaf 347 (packHex 0 [
                0x3000000000000250381d2737a4e88ca11829711,
                0x141c0ec5c8a04086bca0087690078e4cc01340022cc6020,
                0x1a76a2239d1eb71d90000028183000835dcf2217d1214f4])))
            (.node
              (.leaf 348 (packHex 0 [
                0x300000000005adcc752f423d7,
                0x5f1d2507f7a3c0f146221c38826e60a000000000000075e5,
                0xbca3d6c87f06db80b210ce0da007b914a100000000000000,
                0x2c9d4d54f980ef75867aa0800570010e31018009e91685,
                0xdbb8eef3e600110001270a1800f0a69a38e62493f2c00000,
                0xa030c0018d8552f13b2e63be408c0008a24615f293ae9fdc]))
              (.leaf 349 (packHex 0 [
                0x400000,
                0xddd02c85ebb757107aa2950b40b3c0598509040,
                0x1e525ae7741e73db3400010620400025fb82c1d8ec68cda]))))
          (.node
            (.node
              (.leaf 350 (packHex 0 [
                0x38000000000840521a11d51b2df1d7dc3e37c81d24e3b485,
                0x96fc8c0c0000000000002d5037ff15ade1f62c363d5e1bc1,
                0xe68128a59414000000000000000812cbb0fb70acf489efcc,
                0x1500f9003d7e202008eb1a98227e54f8b9d004000065f182,
                0x2d2d584b0d678df297000054880c001286db6a24513e54,
                0xf82080034d1ced6c9f5bc3630087000b28121928933391b8]))
              (.leaf 351 (packHex 0 [
                0x1000000000005d6ea86f6c9ac5f60742ad605c0d,
                0x90c19f623d98c603000000000000001115a80bf659c1840a,
                0x6bb706404f4016f3c80400008386654f36d836ac00780007,
                0x585040012fbab6ff63048c8d41040003e48e5447e37ca006])))
            (.node
              (.leaf 352 (packHex 0 [
                0x60000000000000010dde0f46d780a6a49,
                0x87bb06e05a801c868908016d9bb3f179eebbc77400840008,
                0x7c50800d6c226e0f0148b690010700032d0182944ded1196]))
              (.leaf 353 (packHex 0 [
                0x2000cf,
                0x15712fce0e9d6b200400004022830002e9f14c14c45f6fe8])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 354 (packHex 0 [
                0x3000000000000022302310a4d1d6850e7,
                0x25270b80ba005ec0ca0400891d58bb835c7aa72000d40012,
                0xe46040015a675cfcd6155dea81030002562c714e51dc99c2]))
              (.leaf 355 (packHex 0 [
                0xc000000000001a4f930f557e78c51843d45bc098a10c,
                0xbe0af34a5820119d67d5ed72dbee43a0280168002d307020,
                0x12d33ead9de76439bc00002e1830002c99b14871c722342])))
            (.node
              (.leaf 356 (packHex 0 [
                0x60000000000000d7aa99496176f9d0d55,
                0xaf330f411480b7698a0807d7bea801ba710a677c0114001d,
                0x58606001353814e386d428e0c106000b27b668cba67f23ce]))
              (.leaf 357 (packHex 0 [
                0x780000000000198b3c8b2,
                0x4df491c83c4b254f8151661d841bfaa0b180000000000000,
                0xc8bec8a929ca1e3f38f1620c80a1802f4090240119378f0,
                0xf0c2ff6dde801b80027e0c2400333a075e64384e5cf80001,
                0xc41200163a7ea776b12498200900003b4c24d7bc09fa178]))))
          (.node
            (.node
              (.leaf 358 (packHex 0 [
                0x100373,
                0xa8ca1ff99462bcc0070000a5c30100038f35360ff2968812]))
              (.leaf 359 (packHex 0 [
                0x3800000000007377e6907cbc9c5e1e5cab7298191d82b643,
                0x52ff4b0c0000000000000407e69fc479c55ca1bb84be1701,
                0x7480bde51414000000000000000837d7dde844c9901d1464,
                0x1200c7002a5f2020051764855f731ae694b00350004ba182,
                0x359f9d1ed7f4cffd1900004388100159f3923b466dbc86,
                0xf8208000f82f1458ff0bf553c0870009806f07d3f7cde3b4])))
            (.node
              (.leaf 360 (packHex 0 [
                0xd00000000019,
                0x2110ef6c68acc07d66fa784a50384646ee09ff0518300000,
                0x5aa5bdcb51989f65f486c2eec0a0a70d640be55e5,
                0x8b000000000000059a8922bbb198b81ec9db7f0c60cf0071,
                0x410a140000000000000038407e7b18cc6f4fbe61360ec0c8,
                0x43639224000000000000000c5da9432e01338cafcc4411,
                0x80c10028192040438a9a10643472ee17301400ba0017dc38,
                0x7001612903c9b368108de005a000718307002d71395f70bd,
                0x458b80002a00021c2870022a6d83ebc2f8b6bb0000050103,
                0x80153a6be0363e938f1100000b861c00791518cfd26cb94d,
                0x1820e0025adc9384bc4e9db1c08d0002f9e0bc7989bb64b6]))
              (.leaf 361 0))))
        (.node
          (.node
            (.node
              (.leaf 362 (packHex 0 [
                0x300000000,
                0x9717edbe68fe71f9b812f19bc0a0a70d6e0bf37458a0,
                0xc5da0ab595004f8580703f0760644021d1c,
                0x9100fed6c03d81db0e8431405402e8005fb0e1c01ff1450e,
                0xb34ceda15a800a8000870a1c00c614c69c0a9cc236780000,
                0x5c30e00251864efc472616ec408d000392f8c5f922cbed1e]))
              (.leaf 363 (packHex 0 [
                0x1c0000000000062deb785e783,
                0xa14cbabca754c0c8ed15d81ae3d458600000000000004602,
                0x91fd6f8dac8f54f8d610b80bb405fd4090a0000000000000,
                0x3345017488a80eb6e9796090064001558101001c3b5a25,
                0x9ec463d3b8001a8002608c1000668a4dc255ff3c47400002,
                0x1c408001ad990ec52cf4ebc2410700032cc2ee5862d8d016])))
            (.node
              (.leaf 364 (packHex 0 [
                0x48330ed01e72b4c2a790004002b80086e47060,
                0x12fd77710c63f5e807800005018500038b18ee0caab167ba]))
              (.leaf 365 (packHex 0 [
                0xc00000,
                0x1dd257bdf41b9c4cc5fa4f066051c0181108120,
                0x46b9b6e5163c3bc6dc0000861900003f890414f683e4752]))))
          (.node
            (.node
              (.leaf 366 (packHex 0 [
                0x1800000000000909446ef5c77c29cb996e0fb89d0c,
                0x520a5c1e50204aa782f6c4880b9f30e0280160002b787020,
                0x22f8679aadfab7260c00002c1830004b75c9301e0d53e48]))
              (.leaf 367 (packHex 0 [
                0x100057,
                0xfefe7d94a59777e00480004e828100024f5f50a5534c4a5c])))
            (.node
              (.leaf 368 (packHex 0 [
                0x180000000,
                0x2293d9ef672f256454ed22b7ec0d0f9176c1e34aa5850,
                0x9b3cf139825485c832a3a1d0a409f4049344,
                0x9085d3fe9468a60a9f5cfd406c043800b168e0c004f7081a,
                0x2f34b1896800e0000d68a0c0048137df3bcbaeced780000,
                0x80306000e24a21af26901158c0860006c03475cbdaa09712]))
              (.leaf 369 (packHex 0 [
                0x200000,
                0x2a71ad049fd8cf33992cd04c035800bf4c8020,
                0xaf30601ad829e8ce000005e1820014343a56610905ddac]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 370 (packHex 0 [
                0x600000000000000a8c1ddd5ac516c37f6,
                0x916d0a80a5404df2090800785ff16e4217fccfbc00c40010,
                0x8c60600025412dccd6ff14f841070004ec9be0ac136a0fe8]))
              (.leaf 371 (packHex 0 [
                0x50,
                0x262dc7a0ecd86fec02fe55550d80ea808b598,
                0xa091f8e308d818063c4f8f408805c00128d100c0059d3d0e,
                0xaaf77d9164801200013c0a0c04991b8b2bb3f3a02ce00000,
                0xa8306001a78eaf1a7374685240850002f88e398b8ecaae1a])))
            (.node
              (.leaf 372 (packHex 0 [
                0x40000000000000a15,
                0xba4410f14ab6a7cb2ca50d20df00802a0a06237bb2b2a922,
                0x502f9b4006003b0008d90e08013372d345504fb391d80002,
                0x70404001c781fd99aabfe049c0840026a71ca0cb032dac22]))
              (.leaf 373 (packHex 0 [
                0x400000,
                0x446d41a1e4deb2f8d8573708006f80287289040,
                0xb626565093104a5dc0000ae20500028e1780442600c266]))))
          (.node
            (.node
              (.leaf 374 (packHex 0 [
                0x2800000000000e2d55722,
                0x6a6edb713fe81678151621d101b4660b080000000000000,
                0x1f9615fdcdef863a7da4260c809f802e3a100c01147dfe2,
                0xc8e5b0e672801b0002728c0c009ab4039649ac2201e00001,
                0x8306001b5f6068183ae90ed4085000ac79e1c55842b876a]))
              (.leaf 375 (packHex 0 [
                0x40000000000000eeb,
                0x9b91e33666fee58862d30ec10940ab5dca067c9c4a8fe061,
                0x48e4e2c806c043000aff8e0800ada2d779aab7dc83680002,
                0xd0404004a1e002072c4119d9c08400127be755d53e48ab52])))
            (.node
              (.leaf 376 (packHex 0 [
                0xc00000000002eb8bc541eb88af3dd4afdb4740c0e314,
                0x941858aa58210324a8b53eb697fa3f203201f0004cbc7020,
                0x9a25f5a80873b73e800003c1830007a3b05f89d743369e]))
              (.leaf 377 (packHex 0 [
                0x380000,
                0x547144fa78e85449f9b2748b8980bbe098ecc5060,
                0xb4c4d25dcb76a073814a3b07e06dc027730,
                0x90a8e81fe3fda69e7761d7c068040000a2d0e10005e86fd0,
                0xb236b2315700128001500a10005f9694738c23d236280001,
                0x584080016decb4f73bf903904107000f6c80b10bdc6540b6])))))
        (.node
          (.node
            (.node
              (.leaf 378 (packHex 0 [
                0x400000000000002be,
                0xd3ec4fb070c54c5bbe310ac0ab00527d89061a51971a970a,
                0x68fcb67405403080065a8e08008956d8e2d9c13caf780001,
                0xf44040008af76a4ee0b3591380840003bdb2978f4afaa87e]))
              (.leaf 379 (packHex 0 [
                0x800000000000003f60271a5e,
                0x25b626d2bb70848042201ad86481004999f15781c5fdd474])))
            (.node
              (.leaf 380 (packHex 0 [
                0xb0000000000b687ff6c31bf771a,
                0xf4e2147ee303a4cc7d60c45a0182800000000001b8d20820,
                0xe404845518e189cc0a0a50d1c0b7d4e5890000000000000,
                0x34aa20ebc5f8e3663d7cc2b0b00af80560e0910000000000,
                0x3209bae285d40c12f94ae60bc092802848901c6071d,
                0x79bd17728aa57b80c807a0012db1c30041027de34a076e59,
                0x750033000469183001f186b8d48485c6cb30015000108143,
                0xb91a906e970de104600001e8618003a5082806c8ffcf1,
                0x3020c000ec6fb177fe4961d6408b00040e58c34417f120ce]))
              (.leaf 381 (packHex 0 [
                0x180000000,
                0x828a0c04462a12a52bfb7557c40c0df1412175a925850,
                0x1a45432ddd1268095e2d1b309608c003b054,
                0x90837b4ca4619b58beb8f3406403d0009528e0c00fbd1855,
                0xc4da5ab120000d0000bc0a0c007e940dcf70abb30f680000,
                0x7430600013b3d9c7c57c3fd68086003b56cdeb108dcc549a]))))
          (.node
            (.node
              (.leaf 382 (packHex 0 [
                0x10028d,
                0x181a8d2bcdc581c006e000a04301001ab57c00fa087e6ed2]))
              (.leaf 383 (packHex 0 [
                0x400000000000032ef,
                0x511c1b99bf5d606373f310c13ac0e3b84a066db3387d9a1d,
                0x5506ef0807404c800d9a0e080019c0174ccfc6f7dd680003,
                0x40404000a5b18b3e04f5e89b810400302992e93ec16c5a62])))
            (.node
              (.leaf 384 (packHex 0 [
                0x500000000000c5b302862,
                0xfe00d85a17a24c938181c8295c311a10b100000000000000,
                0x5919cd9ea53b5c8201c0fe0f40d38049ec92180545ced4a,
                0xb9ae3c309b802180037a0c1400d8ab7ba4c93f6fb7c00001,
                0x4c40a001fc97ff0e4fee3179408a0006eb652a5d34bb75c6]))
              (.leaf 385 (packHex 0 [
                0x1000000000008e03576dddfddc9bc36d8aeb1c0f,
                0x955243e3e8418603000000000000001569f79cfe3eaf99a5,
                0xbe9078065c022b28904000994e68e9cc61732ec008c0009,
                0xa05040016a417219f3cd84dfc104005ab077176af45b186c])))))))

/-- Kernel-checked Algorithm 1 certificate for `322 ≤ b ≤ 385`. -/
theorem certChunk_005_ok : ∃ node : CertNode, verifyNode node 322 385 = true :=
  ⟨certChunk_005, by decide⟩

private def certChunk_006 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 386 (packHex 0 [
                0x300000000000000190d29a95c888d35b4,
                0x892b08006f80285f490400182896a1e14515dd5c0098000a,
                0xa4504000fedb1d3a1ff393acc1030003c75f58e6618e8288]))
              (.leaf 387 (packHex 0 [
                0x28000000000016e6e3966,
                0x6136c8f36df30a4e81516a1df81cb5b0b080000000000000,
                0x24360d9ba3736a712465ee0cc0a300301b900c01edb9a6d,
                0x64ee5eb0b8801b8002848c08001044fa6f988b8f44f80001,
                0xc3040007af01f2ce0ea2e39008500071fdfc1457e0aaa96])))
            (.node
              (.leaf 388 (packHex 0 [
                0x400000,
                0x40521f41d739e59bfe9df8d086077802d5949040,
                0x178d032249771538e40000b82050013e76b9134abe8ae5a]))
              (.leaf 389 (packHex 0 [
                0x180000000001b4a068f118047baba85f6b3a8c0d9101a,
                0x822520b058434a9c95467de7697d06a03802480065787060,
                0x27796af7c2f39ea41400004418600081ddd868d0e8b6b06]))))
          (.node
            (.node
              (.leaf 390 (packHex 0 [
                0x24000000000094c2a67984b03db5eef236ac240c0d,
                0xb138016437a58800000000000008d6367f966930403598d3,
                0xa70d40e2c083c8ca0e000000000000000be27477b6640e0d,
                0x2771fe0cc0a48030c110186367b6f281d02bb4d5180c8077,
                0x12091c28006708c7c71a8ad242a002b000356182800876,
                0x8ed941ea6dd5f400004e88140009940fbfb930e0e0300000,
                0x7430a002e7a69aaf434da743c089002029461abc17f395ce]))
              (.leaf 391 (packHex 0 [
                0x29f8aa8101577987a1b1c048032800ad308020,
                0xab1d7697b2b797c3800005a18200021500b1b566734952])))
            (.node
              (.leaf 392 (packHex 0 [
                0x24000000000245f6c68864d4bffe789cf237ac0e12,
                0x41d442bc77a608000000000000c6caa43d4515b45633f860,
                0x3f11214540f05cca0e000000000000010e07d6cf9d4a34f7,
                0x481eb21000e180527a921a33ac1f1d519c8c28bea00f009c,
                0x1c4d1c2801be3f9e4a5be17eafd00360004db182800975,
                0xe995481645dd3d00006a88140253ebf0ddd50f3f60c00000,
                0x9030a0015f5cf457e3960e52c10900060b8e304c0ed280b2]))
              (.leaf 393 (packHex 0 [
                0x200000,
                0xde8d4d5d12e02a8c71516107a069c024ffc9020,
                0x12bc2243531061b16c0000a6202001f17f1007451e13e6e])))))
        (.node
          (.node
            (.node
              (.leaf 394 (packHex 0 [
                0x100000000000002361a5e92d2,
                0x8dcb8eced50387107c804d0f25020002ba96e6b4b2037f3e]))
              (.leaf 395 (packHex 0 [
                0x1000000000004,
                0x2edf59a5db5ab8043abfb87b2064760ad60d44f72c380000,
                0xdaa48bc99fd62d8c24630886706d803e35c5060,
                0x3bfb13e22ad26d397812705a04500123a4,
                0x80a0799fdc6151aa8dde7f405002b8005570e100109c41fe,
                0xa4acebe9d4800d8000c80a10005df3b63832eace45600000,
                0xe830800217a39c8a109fc26001080007bc95efa37b2ebb78])))
            (.node
              (.leaf 396 (packHex 0 [
                0x200000000000a,
                0x50f6323b6e9dc235012df92aa074988f8318213f30700000,
                0x361bbdf1db0b3041fe2f0c88881095e068f9250c0,
                0x3ca67b03dc423bfd784f5b06e05a801c8a8,
                0x8142198b1fc26d990dd6adc05c0368007c28e24022177892,
                0x183bf1f55801080010e0a24011377ffdac846c983280001,
                0x2441200529d77f0967ebc22e4110001e25a80005e1b73360]))
              (.leaf 397 0x50004e28c78eb6ade33a8)))
          (.node
            (.node
              (.leaf 398 (packHex 0 [
                0x380000000000bb2357007d845b97cdca969eb81a208319c4,
                0x27650b0c000000000000160565214ce80197a9df59c61901,
                0xa100e54a94140000000000000009e9f5e7914c84211864ec,
                0x1300db003170202005bae823ac1a678c3010039000554182,
                0xefa0b1e76f54cb729000049880c004a798a659539b477,
                0xf820600024b76d3d0f093907c087000519acf8cecb7a8208]))
              (.leaf 399 (packHex 0 [
                0xd00000000014717b76e52d8bf5e5552c8cb0b03a4cc7,
                0xd68c469618300000000000096a82143a08d76b9edf4b15c4,
                0xa8b50efe0e5c5a58b000000000000144ff1d366fcbe6a00,
                0x49a1dd0d60e54086664a14000000000000000b718414782d,
                0xdc29dcbe3a0fc0db004e9d12255807572f14148086a3c812,
                0x80d1002dfb20404ddba47cd1b622048dd01600c8001ae438,
                0x70065ce7505a432f7a05400600007dc307001810c04a1c6d,
                0x9ad5ce002c00024c2870040e7f3da8e5fcd68f0000056103,
                0x3bf30aa0d7fde86000000c861c00d401e6a741d0946b,
                0x4020e0014ffcb64a11875180c08d003080eb6f53da19e712])))
            (.node
              (.leaf 400 0)
              (.leaf 401 (packHex 0 [
                0x300000000,
                0x3a1c87bdb096aede771ec2bcc0a8b50f080e6bb458a0,
                0x6bfdab63346d29f11aa29507e06dc027700,
                0x910172667d9bfd3e5ced1e40580320006bd8e1c02b3b444b,
                0xacaf01d935800b0000930a1c006c6ce9cbf4f54167980000,
                0x6430e00240a5e809c7cab69c808c000257a0d8a16ce5e44a]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 402 (packHex 0 [
                0x1c0000000001005475313932f,
                0xdfe455bdbf1cc0d10518f42190a858600000000000013122,
                0xb6a1f98eafbdb8b2c990c80d180739b090a0000000000000,
                0x70274ddd0ce1691cf731609806e0018e2901003b3a6106,
                0x5fe4378907001c8002ad8c0c00202d888a4b2ae0ac500002,
                0x4c4080045989482573e362684107000201ad873ca076e0f0]))
              (.leaf 403 (packHex 0 [
                0x30000000000002434c55df3553aa53284,
                0xe07f11214580f0b38a040bfc6c9c76036123b12001340022,
                0xec60200249c3b460793c7f414103000480ebcdf0a4f2887c])))
            (.node
              (.leaf 404 (packHex 0 [
                0x2000000000008,
                0x3b008842db64fe53734754c2a0749a0fbb18b31430700000,
                0x1035fa654310b6ee63e085b1882097c06b18050c0,
                0x41699908092eced267581b06e05b401d058,
                0x81429052f77027d5f6d537405c0370007dd0e240119616ac,
                0xbca8ede72380108001108a2402dc51a46d5476d96fb00001,
                0x24412002e2f68e47e908ef0101100007ca5a26539a06f62e]))
              (.leaf 405 (packHex 0 [
                0x2000000000,
                0x6ba6ccf456b368a3ef39ccbfbc0c8ef160e1b530258700,
                0x1f4b3716df93da946e8bce090d00de407f91ca,
                0xc000000000000000abd59525ce8579f9410360b408c0025,
                0x39101426958ee667c0a63a9a2002c00056e0c10000b59829,
                0xfe19c39cf6800d8000ca8a1000d1198671a073b3c5e80000,
                0xec3080030809af96190baf16c108000385db1f3b8f97ca9c]))))
          (.node
            (.node
              (.leaf 406 (packHex 0 [
                0x200000,
                0x4298c169b14297a28fc00b084074402b6589020,
                0x10a66d4b2b906f76c00000b420200055431cbd51f4984e2]))
              (.leaf 407 (packHex 0 [
                0x50000000000016beb5,
                0x2a3646a00301b4f39112a16d0123580a080000000000000,
                0xbbbf53373efd890c98d920ac08300215d900c0074eea70,
                0x1d9eb66c2d00178001e90c0c0041055f6193a86681680000,
                0xe030600081127ee64cd961ba4085000c69fd77671f304e9a])))
            (.node
              (.leaf 408 (packHex 0 [
                0x8000000000000cead8d1d8edc59e9b241b4,
                0x4f11814e40fbd88a0e000000000000004f6585b457a900b3,
                0x414d6a1040e70055d8121a708bf285fdbeb81f2ed80f00a0,
                0x1d431c2807c017f76d31d2090f900370004fc182806260,
                0x9eeba5408201a700006c8810000e5e553098efd5a4680000,
                0x9430a001a92ca914d600f07e41080002e66e7b02f731a78a]))
              (.leaf 409 0x10016574d6d258a7b20f0))))
        (.node
          (.node
            (.node
              (.leaf 410 (packHex 0 [
                0x2400000000009e63ca35535522e1ee63df226c0c0e,
                0x1144c17cc705880000000000001fdf6c6b752145fb8b5042,
                0x810da0eac08bb38a0e000000000000008d307037c783d48b,
                0xd70ae60d00a980334110189068f19cdf4829bb28e00c807a,
                0x12cd1c2802c5d3877e64ba08663002c0003731828008d0,
                0xd664c088cc81d00005088140066bb38c037b7367dd80000,
                0x7430a001acf7471f37bb59b54089001abd634368915007a6]))
              (.leaf 411 (packHex 0 [
                0x1000000000002487f1e47ea6f4bd23626d17dc0c,
                0xe9154e19c9a05830000000000000011cea1bbbe223e30d2,
                0x3b1705a0444011cf8804001ece18b77879272dec006c0006,
                0x24504000bb16d61ac1e1c9ac810400034afacb0d866dfed2])))
            (.node
              (.leaf 412 (packHex 0 [
                0x200289,
                0xda87dbf0403d15a00640008783030006378012ac19356036]))
              (.leaf 413 (packHex 0 [
                0x90000000000000061d940edf6beff2515,
                0x8a5f08006fc02894890c001887ae15cf8fc8e2740094000a,
                0xa450c0035406558d085741bdc10b00036189b5497a81e302]))))
          (.node
            (.node
              (.leaf 414 (packHex 0 [
                0x40000000000007593,
                0x668f31c0aef7d6dc489b136180813dd28a07c2ebfda9a4da,
                0x81faae8c0840588011688e080006ebbf310f58b783d00003,
                0xd040400115d110ed7bbe20dd010400065e863735d9082b36]))
              (.leaf 415 (packHex 0 [
                0x200000,
                0x5b7e03fe77f1be198556f05e0488013ca08020,
                0x8d4c66414ea5d7f24000078182000908b24bfdf6ace4a2])))
            (.node
              (.leaf 416 (packHex 0 [
                0x50000000000098db9e861,
                0xd068a63f7fd9523b8191e02c74375d3cb100000000000000,
                0x8df9ad0ad3df6ae6db25b21000df8051289218086f9a9ff,
                0xf515c6911780230003b78c18015202fa6e5d4a6137580001,
                0x5c40a002651482199b72fca1408a0129580e974412acd9ae]))
              (.leaf 417 (packHex 0 [
                0x200000,
                0x133ebdaf5cbe7f21efa9da50920860036f589020,
                0x1c9ad4f0bbd22ea98c0000ca2020004e0f989ba0b525ebe])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 418 (packHex 0 [
                0x1000000000000958033baaf0c53317771f8dcc0a,
                0x8bb0fa20f66c658300000000000000020f70b8ad62f2d2f6,
                0x4d04c036000c174804002c8c778b1c7f41cdcc005c0004,
                0xbc50400152958ffccf592a87c104000247696257d85cda22]))
              (.leaf 419 (packHex 0 [
                0x200000,
                0x3ab3a0727aa657a219910b50ca0d480766b09020,
                0x16cbf6ad2bab0381bc0001282020011ba515c821e7dc52c])))
            (.node
              (.leaf 420 (packHex 0 [
                0x500000000000208498,
                0x5347ebdeddd4a7e60a78b00e5a0d598e5090000000000000,
                0xb9d2e7ed798ee8e41f0baab0ba0be406255c910000000000,
                0x1f6eb63d90bb77514368760c409d802d45101cf3013,
                0x34392859a4cda280d00820014d71c3004ee9b4ae02a3787e,
                0x9f00360004cc18300175d0ccc05869dd8ae001600011a143,
                0x128d66f7466ed880cb0000208618003afd6947418a75da,
                0x7820c002ba768105d74d132dc08a00066a3b732d9e4598c6]))
              (.leaf 421 0x30004ba5214c348187b16)))
          (.node
            (.node
              (.leaf 422 (packHex 0 [
                0x200000,
                0x163d34c2064c34b3fa561046031400a60c7020,
                0x1925e0f10a537baee00000581820003ec07c0bc1f9ff902]))
              (.leaf 423 (packHex 0 [
                0x28000000000037f551ee2,
                0x5b73ee9c3f126fc98181b827502d1b48b080000000000000,
                0x2fa3ca389fc9c71ae7982e0ec0ca8044d9900c03384e643,
                0x8c0801c1ef80208003488c08004c22e0c4c8fc4825280001,
                0x40404000483074ea30bd02a680850005692946618705a472])))
            (.node
              (.leaf 424 (packHex 0 [
                0x400000,
                0x55bd716c6e3680176bd0906e05a801c8d08060,
                0x373a699697be00387c0000922050004ff35bac5d43412f6]))
              (.leaf 425 (packHex 0 [
                0x6000000000000009c2dd1ba2fa0139fcd,
                0x234b08c080803329090800350d14a9873feb725000a4000c,
                0x6450800d43eff77b29f4eb98c107000a087440dbaf38f87a])))))
        (.node
          (.node
            (.node
              (.leaf 426 (packHex 0 [
                0x30000000000000072a262dcfb5f4f73c7,
                0xba7d072060401f9888040099d78698665632d4e800880008,
                0xfc504001b239c37b1eddac560103000285e823f9a2779ec0]))
              (.leaf 427 (packHex 0 [
                0x9000000000000f0f120a6db24d22c137ac5f,
                0xd13e18fc153310a100000000000000402ddae880eb87fc97,
                0x1c5c614013100880b121c000000000000000448ba3d1271a,
                0x44515492c1400e800369020303f98504b5c2da139d2c0058,
                0xaf1182801892738c429446425b00210002311428002ed,
                0x3d05cef966a64000038081400b35610731e26bddfb00000,
                0x5830a004df43beb2fc7b733dc089000436421c059313e95e])))
            (.node
              (.leaf 428 (packHex 0 [
                0x18000000000025717f8f0c962e9f0eac0ac13c0b8d312,
                0x9a1493645840c1daec2874dd076848603001cc0044187060,
                0x22ba4c3e905f7f0de4000038186000252dd836105c0aede]))
              (.leaf 429 (packHex 0 [
                0x2400000000002b9e76c85206f42cffdc8953040b0c210,
                0x8e10efb25861819eeadde61f9d35fea02e01a8003bcc70a0,
                0x137f50bc1dde8883d6c0000341890003e0e22a5a0983b300]))))
          (.node
            (.node
              (.leaf 430 (packHex 0 [
                0xc000000000043fd5aa0c1300c19d4bf58c9ac0d0ff18,
                0x281fcb485820f36df784f8964ae7d6e0360224005afc7020,
                0x326aebb5be90d2c3c000040183000223cb767d696931a0]))
              (.leaf 431 (packHex 0 [
                0x200000,
                0x237b8165840d8cf1795a99b0aa0a840502b09020,
                0x21ee4fa4c87bc6631c0000f4202008f146af18a52f077cc])))
            (.node
              (.leaf 432 (packHex 0 [
                0x180000000,
                0xa95a6fb95a45a1f132693c872c0e11b1bf028847e5850,
                0x48f6569208d1c1e6b865f410b60b8005d16c,
                0x90908b7d320c7cb26615c9007404b800d5d8e0c006941da0,
                0x2b0b5b74a5800f8000f58a0c00400700072d7fcf9dd80000,
                0x8c3060036b0f146bbe5e4300c086000520d920c296736b62]))
              (.leaf 433 (packHex 0 [
                0x800000000005624bf7e4fc0b958,
                0x5345cc8fa40d10318aa20edcc582000224dc3ef3cd1585ca]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 434 (packHex 0 [
                0x2000000000,
                0x863540a13a4f917f9d5a8e1fc0a8b20e9c0dc10058700,
                0x1cc6287d60457c4ad57da170a209ac045dd89,
                0xc0000000000000002cecf4a557e429654bb660900668016,
                0x2e101407b3e709e142dfdb2ac80220003850c10011618b7e,
                0x5faa3e8ce9800b00008f0a100050123509c332863e900000,
                0xb430a00307a34cef95fec322410800072b14e12c7948eea0]))
              (.leaf 435 (packHex 0 [
                0x2000000000,
                0x16bfcbb74ef3a54befeba967bc0b8d412ba14cd6658700,
                0x36c4cc02cca5a20c5d833470bc0c0806456c9,
                0xc000000000000000ea4f42c448287642174960a807b801e,
                0x3f90140e66bdad13be0e8ac81802780048f0c1402e141ec2,
                0x4d481247ef000c8000af8a100004b833b3d56d5072800000,
                0xd4308002e35540592525b85541080002c6f343a4040e7c64])))
            (.node
              (.leaf 436 (packHex 0 [
                0x100000000000000010a546a98,
                0xb827f1d9c9fe82601b00060a2402000262b04f1ef3622a04]))
              (.leaf 437 (packHex 0 [
                0x7800000000018fe5ce65f,
                0x5d27683be63001818181b6271c2cbb94b180000000000000,
                0x8a1da752d911d442f69b160ec0c9804451902408da295d0,
                0x866e58420d80208003428c20009dc65e9dcfd16018a80001,
                0x3c410000066b0b5c37cdb310008f0002f1b4477a347102fa]))))
          (.node
            (.node
              (.leaf 438 (packHex 0 [
                0x1c0000000,
                0x850036f5242a926fe972ef26c0a8bd0ff20fe93a5860,
                0xf9da54aaad9deb0e49317b09808e803cd80,
                0x90b166a8365875e07c3912407804f800e8a8e1001ad5a808,
                0x664592dad80160001bc8c100021007e2dde29b0a1580001,
                0xa8408005d18368606429b662c10700127697fb68794b4ea6]))
              (.leaf 439 (packHex 0 [
                0x380000000001a8c4770f59b1f04787d93f2d781c23838545,
                0x225e8b0c000000000000600be3e08c7d89444315ed661b01,
                0xd0811251141400000000000000062ae43b2a1f0a3c05df74,
                0x1480ef00394020201244deb804a4b937680003d0005f9182,
                0x3f19b9240db723a54500004f880c003041e7453f51c4e1,
                0xe8206000f472ec32d3c21697c0870005bb6d106afa16659e])))
            (.node
              (.leaf 440 (packHex 0 [
                0x300000,
                0x1727c70329988ee98f812dc48c0b0c410b2112d665,
                0x8b0000000000001888803572866519948c6b6b0e40fd009e,
                0x29ca14000000000000021884d016ab5e0112b77f1a10c0ef,
                0x805b049224000000000000000b041f6dedf66422482a7c13,
                0x80e30034612040ad5f9d1bac4c0810b7d01700d6001e2438,
                0x7003e2e519ca8f6255b9c00640008ac30700372adc35e929,
                0x7c6dbe003000027e2870052c7c523fe148c623e00005b103,
                0x8092d22f03cfc85725ef00000d061c023ee9e0290b158e74,
                0x5820e0059fb3c0f0ab5184d4408c00066c4526ecdb9d2262]))
              (.leaf 441 0))))
        (.node
          (.node
            (.node
              (.leaf 442 (packHex 0 [
                0x300000000,
                0x157efc8a6d52aadcb599fc2a9c0b0c410ba113e0c58a0,
                0x40874617827d08d8e89387086078002da5c,
                0x9100f88b06e6144943fe61005c03580078d8e1c004e5037c,
                0x25b9aa5a92000c00009f8a1c002f45fbaf685b1e35d80000,
                0x6830e00096567611426d903ec08c0002b2d6a7341065609a]))
              (.leaf 443 (packHex 0 [
                0x1c0000000000c67e8c6d1ec50,
                0xb9f2cd53feb140e11e1c522972c458600000000000011080,
                0x567ffd99fc04c86e13d0d80e9408a33090a0000000000000,
                0x3b58509a92c8e651a4b120a4078001ccc9010052cf86e7,
                0xb06d2850ed001e8003000c1000a432025e11abae1c300002,
                0x8040600027b19d26cd864ee30107000435a486762dc5f90a])))
            (.node
              (.leaf 444 (packHex 0 [
                0x380000,
                0x12a5fb20135116004e6ebed718be10121021065060,
                0x96206245ee5a755508e42f09808f803d898,
                0x90ab10e99bd224696e964fc078050000eac8e1000a99f786,
                0xe5cde0df2980160001bf8a1002375e4df2b5713cc3b00001,
                0xa84080011a862321cd49318c41070003418dfe7b09b55980]))
              (.leaf 445 (packHex 0 [
                0xc00000,
                0x709cabd9b12e6464685a89078065c022ae08100,
                0x2f7a70a535ee950c3c0000a020f0003ac77b4619309a76a]))))
          (.node
            (.node
              (.leaf 446 (packHex 0 [
                0x200000,
                0x14015a6b7509af6c129ed4109c09380407109020,
                0x11ee7fa416035f7f400000da2020005f65390c0e10007be]))
              (.leaf 447 (packHex 0 [
                0x2000000000,
                0x5e33230332de2c9b46326c7bbc0b8d7131615792e58700,
                0x2c5ec8bcd2976e678b3a95f0be0c380671b49,
                0xc000000000000000a47889b83df0b24ff1e5e0a807d001e,
                0xf110141c833fff5a093fd734200280004a48c100092bbb05,
                0x6492f2577e000c8000b20a1000484ce6b75465f0f5500000,
                0xd430800386f3b53f00d5ed46810800046d96256a4f8e0424])))
            (.node
              (.leaf 448 (packHex 0 [
                0x4000000,
                0x1ccb8787827b77002a37a64ce8b50ef00e45dc50700,
                0x25e179050fb3a5d7dd025e30a409dc0481e89,
                0xc000000000000000292298c7450f6455c193e0940680016,
                0xc68e1407067d244a0367b31d980220003988c1000d17d4f7,
                0x12181d989a800b0000910a10016c21ad83312c1011600000,
                0xb4308000c9585659d792be30c10800082a60f79ced31f51a]))
              (.leaf 449 (packHex 0 [
                0x100000000000000a39483e17a,
                0x2f25da23fdd885b05ba02e3344820006c1d2f7cbb4382bbe])))))))

/-- Kernel-checked Algorithm 1 certificate for `386 ≤ b ≤ 449`. -/
theorem certChunk_006_ok : ∃ node : CertNode, verifyNode node 386 449 = true :=
  ⟨certChunk_006, by decide⟩

end Papers.arxiv_2406_06191
