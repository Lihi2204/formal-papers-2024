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
# Algorithm 1 Kernel-Checked Certificate Part 20 (`4226 ≤ b ≤ 4481`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`4226 ≤ b ≤ 4481`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_066 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4226 (packHex 0 [
                0xa00000000008c6672c,
                0xb80c02ae4297530cbc7240394c547cc49100000000000000,
                0x21893d752efb635a9e7ca2611c1058069590e1803e428195,
                0xa2d1c851a3802500041a8a1804a929ca9e0d58b9d3880001,
                0x4430a000f8948dcc57b8e57c008a000290ace07f58eb0066]))
              (.leaf 4227 (packHex 0 [
                0xa0000000000019ef58afefaf802aef,
                0x2470f962bc3948353b690100000000000000012cbb51fb6b,
                0xbfb27bb04d40960029d00c0c008a853c72342d2cfc880010,
                0x68406001fc910c8bb2100251c105000543d8ed91ca789e8a])))
            (.node
              (.leaf 4228 (packHex 0 [
                0x800000000000008b416e3700,
                0x8749bc0791fb85c05d202f834381000b5376647946966332]))
              (.leaf 4229 (packHex 0 [
                0xc0,
                0x60e5d69faa89f25c9400041a20b0002c0a81a98ca337fd2]))))
          (.node
            (.node
              (.leaf 4230 (packHex 0 [
                0xa0000000000000,
                0x4191f8481becf123a8cefa616c16e80b90a0e112358f0e31,
                0x6ca08dff978048000c538a0c009b690d2d84c83e17a80006,
                0x90406000a7dbc91421094fc1c1050002c2f11aedc5d4b9f6]))
              (.leaf 4231 0x530596db7ecc05eee))
            (.node
              (.leaf 4232 (packHex 0 [
                0x200000,
                0x770c2dec8f1f6e17f66e7308c07e8031ebc7020,
                0x918f39935b9fe1c0c00009e1820003244d3b9acf22db6e]))
              (.leaf 4233 (packHex 0 [
                0x20,
                0x52052c980e9025cdc0004262010003535703400a851ece])))))
        (.node
          (.node
            (.node
              (.leaf 4234 0x1000565e8296fd9a73c50)
              (.leaf 4235 (packHex 0 [
                0xc00000000000199,
                0x4e26d6a889c80bb21f2ce628432b82b71010140000000000,
                0x144e890f9ec02203630bbc0b7803a540c1007f6ee97c,
                0xac73dbcf8980290004e50a0c008448e82e50efdd8c180003,
                0x48306002063164802f6fd6b7c10600049354bdb48f7ab5ac])))
            (.node
              (.leaf 4236 (packHex 0 [
                0x10000000000016346b6147960,
                0x1e71165bb0858d0123413d8b240200127db9e174ee4bd4ea]))
              (.leaf 4237 0x100101ccde2419b6dac4a)))
          (.node
            (.node
              (.leaf 4238 (packHex 0 [
                0xc00000000000065,
                0x859bb60b8b92ac8de832c6200250819b860e140000000000,
                0x1d3b9b4eea9f18ae83f19c08d0025af8c1002284a002,
                0x96694a1ba800218003738a0c0058d324f338ba5f8ca80002,
                0x84308007c8246c8bb3514235c10600044305ef1ae83ce0be]))
              (.leaf 4239 (packHex 0 [
                0x40000000000000003e5c7d3bb32fa7e9fb8c6028c0079,
                0xa4502000e31489aca50b447a41020002fb327ce7a1b3c618])))
            (.node
              (.leaf 4240 (packHex 0 [
                0x400000000000000050bc53e97931b2ca736b20644021e,
                0xc602000aba37869c113f6fc01020003401ef687e89c0d1e]))
              (.leaf 4241 0x32210c2ebf0d47db8)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4242 (packHex 0 [
                0x6000000000000083169cb6bea4abf,
                0x95c7b18e15014a809b9e0e0800db7e39201dca456448000e,
                0x70404006134c6ae5e384d235c083000252823d93615c6bc0]))
              (.leaf 4243 0x22726e232514d3922))
            (.node
              (.leaf 4244 0x10003248b8cfc005f1464)
              (.leaf 4245 (packHex 0 [
                0x600000,
                0x1252a825965af467810a2fb0b20b0c0570dc7080,
                0x1480f427e4d9dca4bc0000d2187000e87e1527caff8b896]))))
          (.node
            (.node
              (.leaf 4246 0x9af1ffa6af0954040)
              (.leaf 4247 (packHex 0 [
                0x4000000000000000538df4e20d2d76474903603d000ed,
                0x98602000dbc7acf7175d904f41020003d3240c55272b0346])))
            (.node
              (.leaf 4248 (packHex 0 [
                0x6000000000000018f4118cf6839c2,
                0x3fa4b7c214c1420094f40e080059da47799f90451d90000e,
                0x440400118ca9520dc7b35688083000b64e4abc6e6fe1fd2]))
              (.leaf 4249 0x2fa1e7e41cba6a8e6))))
        (.node
          (.node
            (.node
              (.leaf 4250 (packHex 0 [
                0x2203cf,
                0x3ff5c73a5f72a4001260032c828200082e00f42a53191d84]))
              (.leaf 4251 (packHex 0 [
                0xe0000000000025bfa340a56cdbd7c99fa3b4e2cc3b0037e,
                0x63901800000000000003d87e807bfedeed304c21cc238204,
                0xce491c298aaa12a3bd8eccdecf0008d0017ca142003093,
                0xf443e3d039a08f00015f0810005f6dc2546a133ba9d80001,
                0x40308000c37d568d00a6f0b9c0870002e3763b932811bec2])))
            (.node
              (.leaf 4252 0x10003b3357e4c4b065024)
              (.leaf 4253 0x40004488a1a741fd40830)))
          (.node
            (.node
              (.leaf 4254 (packHex 0 [
                0x800000000000104337c7f231,
                0x56a808fc4f4087b08c805e4fa381000237039c698d217bb6]))
              (.leaf 4255 (packHex 0 [
                0x20,
                0xcfe5f4e24791e041000038c2010009d7fa956f834c58f4])))
            (.node
              (.leaf 4256 (packHex 0 [
                0x6000000000000447b4c4468b2b98cff21,
                0xadc110c13ac0e3a7880805e31bd9fe8f7f7c1a6c0118001d,
                0x845060025ffc045b32b1a8fe4106000a3cf5edf2b72ee2ae]))
              (.leaf 4257 (packHex 0 [
                0x80000000000001,
                0x6dc965783bc1b1c2b97a9821901a080e4e10e0c593915a88,
                0x8550a6330780348007580a08002ab2d5d30cdf9bc1300001,
                0xe0304000c7efd567ffc779c14084000434c7f07a69a3d96c])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4258 (packHex 0 [
                0x20,
                0x1231945d9ce364e27000063e2010003560514732442d4e6]))
              (.leaf 4259 (packHex 0 [
                0x80000000000259c6350e742a,
                0x612e4a61ba358f1165a1bef8a4010005aba1c25702439172])))
            (.node
              (.leaf 4260 (packHex 0 [
                0x400,
                0x2c613cbe62a423a451e294e06900248846020,
                0x68e6c37bf367091a400008818200060bfef327d4b28946]))
              (.leaf 4261 0x10002a4177a09251dbc4a)))
          (.node
            (.node
              (.leaf 4262 (packHex 0 [
                0x1000000000000000103a35,
                0x3d27637d696392101e80076863010043f7f35f3853e9df86]))
              (.leaf 4263 (packHex 0 [
                0x60000000000451f714,
                0xc54b03fa1370c3e150922235184a702890a0000000000000,
                0x44cf375862d48f5b042141215815380a2c58e109c1769603,
                0x8bf86f39bd0043800b1f0a0c008e68d9cee622ffaca80006,
                0x14406002932ceaacd93dd41cc106000c87011ee7da1f4808])))
            (.node
              (.leaf 4264 (packHex 0 [
                0x20f355,
                0xac997909854106a00ea00230e28300288468823bbc7816ce]))
              (.leaf 4265 0x1000e7bac045c9c198fb4))))
        (.node
          (.node
            (.node
              (.leaf 4266 (packHex 0 [
                0x800000000000000b094cd601,
                0xa32a2af3885984403d0017778381009175b8657c7621f736]))
              (.leaf 4267 (packHex 0 [
                0x20,
                0x141d2ce02cb455ec43400093020100027d4ab2f02cd5a502])))
            (.node
              (.leaf 4268 (packHex 0 [
                0x100000000000002,
                0x5ef582b53c32eff85104321c81f8013a470e18d3fb58fa9,
                0x45313c92ad803d0009500a140007b1f66e321abe72f00002,
                0x3430a000ef13ff6f8a46a6e9c0890002946e14faa67f5ce6]))
              (.leaf 4269 0x10002a356cb4e4db18842)))
          (.node
            (.node
              (.leaf 4270 (packHex 0 [
                0x140000,
                0x17ecd786a02af9b0b8ea0d309469894b0a45712020,
                0x1193aa592438f9a72169ba817200764f181,
                0x8072955e7660e4f9f8fc0002a90808003f0a43312979c815,
                0xf020600077fc101a03eb67ec40850003d3217b48832beffe]))
              (.leaf 4271 (packHex 0 [
                0x30000000000000382cc55b8ae601e0b96,
                0xf59d12e172c12b40c8040430d9fa1eb32cfa6b0c01380023,
                0x6c502000cd5579522a7af1828103000264825ec1dcfbe7e0])))
            (.node
              (.leaf 4272 (packHex 0 [
                0x43e286bc6e7eaadb93c9c02fc009d,
                0x3460200041b3b2efb32b9bd3c102007fac388eb7cf5511ae]))
              (.leaf 4273 0x2ee9fe7ebecdee57e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4274 (packHex 0 [
                0x200e92,
                0xdb665f84fcfcdcc00a60013c42830003bd2de19a654d0ce6]))
              (.leaf 4275 (packHex 0 [
                0x800000000001b41b75e980ea72fcd9,
                0xef7def635c4c0855509100c000000000000000a968d4b600,
                0x5e91e92b9ec076001c058c08023bdc29f4c72c25b7a00004,
                0x9830400083fc8ef7a513153d4084000404bbb5174e9a5076])))
            (.node
              (.leaf 4276 0x21dcb3cd8454455fce)
              (.leaf 4277 (packHex 0 [
                0xc0000000000000005b795183fc1f73832c506038400cf,
                0x5460800312a719ca0762c49241080002f23a1954313aba70]))))
          (.node
            (.node
              (.leaf 4278 (packHex 0 [
                0x60000000000000202d419ff1bc15b,
                0x2f46586e16c16e00b8a80e080060ddc77ac0de9817480010,
                0x2c404029ed4c3a4cbe60a1afc08300025fd79590498b52d0]))
              (.leaf 4279 (packHex 0 [
                0x200000,
                0x2e3f3c063e3ca39dcca90927b180207020bc008020,
                0x964f05eb46810ec300002021820002509811d08f973446])))
            (.node
              (.leaf 4280 (packHex 0 [
                0x30000000000164dabbb0ad25237b4910f,
                0x99b1b627142ca98080427fe437b71b307cac29c01b8003f,
                0x48502000f97c68bb340ead79410300398204fa37657c21d6]))
              (.leaf 4281 (packHex 0 [
                0x10468d,
                0x3ee1756e9b4fd9e009e0012142810005b15bef5f07acddd2])))))
        (.node
          (.node
            (.node
              (.leaf 4282 0x10012bf2e024a30cd714c)
              (.leaf 4283 (packHex 0 [
                0x6000000000000047515ee4c5f05a8,
                0x6003a01215c15a00a8238e080047d8d59f5b07e688b8000f,
                0x3040400166add78b238baff140830002d1843fe7d926a1ac])))
            (.node
              (.leaf 4284 (packHex 0 [
                0x80000000000014,
                0x80bef7a62bf38c21b55b49e2402b8821b04100f5e354c341,
                0x2ec1da8118804d800df50a0800a449af9edaa5e583d80002,
                0xe43040010bd8880fe44b934840840002c6ec27abd29a7c90]))
              (.leaf 4285 0x20002b6530735025ace46)))
          (.node
            (.node
              (.leaf 4286 (packHex 0 [
                0x20,
                0xd6c26146bfaab2114c000a2e201000397757bf9464c1fc2]))
              (.leaf 4287 (packHex 0 [
                0x200000,
                0x39ea824b5f6cd4afcb12a0ef12a16c41228108020,
                0x1b87e7b2c0345d537c0001801820002b5f6f73a9d449df4])))
            (.node
              (.leaf 4288 (packHex 0 [
                0x1000000000001934366a9855f,
                0x5e676a65d4c48c3109c1107f4402000342bfc586c89eb4a2]))
              (.leaf 4289 0x521f40a52c2ab3c14))))))

/-- Kernel-checked Algorithm 1 certificate for `4226 ≤ b ≤ 4289`. -/
theorem certChunk_066_ok : ∃ node : CertNode, verifyNode node 4226 4289 = true :=
  ⟨certChunk_066, by decide⟩

private def certChunk_067 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4290 (packHex 0 [
                0x2000000000000ab641dcad9,
                0xeb4bc0e26eba43c4f86430551c720380000000000000bdbc,
                0x86e56f1b355f400f7848041c01a9a23865ee9b79d4f3196,
                0xfbe652015800428428500a3a71b4ab61734f8ca000532102,
                0x80237e6247fe19ad76a200006786140046ac436056838fa4,
                0x1820a0010fb5211103f2ae86c0880002c75c9bcd40138cca]))
              (.leaf 4291 0x6b581220e9b4bd232))
            (.node
              (.leaf 4292 (packHex 0 [
                0x400000,
                0x1d52d5875c6233eef6a6b78311761f501eddac8040,
                0x8d239e13d2413b2cc0001f4184000a0026b79862ba4c3e]))
              (.leaf 4293 (packHex 0 [
                0x200000,
                0x6c65c4f4c0aefa822912742051d02a643322148020,
                0x509491984423bd471400028418200021f76783186673be4]))))
          (.node
            (.node
              (.leaf 4294 (packHex 0 [
                0x200000,
                0x221cea634ad8abb0dc426010bc0c0c064a547020,
                0xd17ca7926aa409e200000e218200190384d5dd092d580a]))
              (.leaf 4295 (packHex 0 [
                0x20,
                0x11de54efa74b95f10f4000bd4201000402c588f6be71c6ee])))
            (.node
              (.leaf 4296 (packHex 0 [
                0x300000000001352ae641b92d54541ba82,
                0x3b211d62b3834d2b080412a024ae62020e7f816801d80046,
                0xc0502000f57911588d94cddd410300021f02e99faa2a1bfe]))
              (.leaf 4297 0x766eeb45e418d49ba))))
        (.node
          (.node
            (.node
              (.leaf 4298 (packHex 0 [
                0x539cd8c618d3db4a4bf5c02e00094,
                0x986020002e551d896d1693140102000392b2b5e8a414c29e]))
              (.leaf 4299 0x454057a597c08659a))
            (.node
              (.leaf 4300 0x10003a5ae6f86d8173f5e)
              (.leaf 4301 (packHex 0 [
                0x60,
                0x1942a23053778ee756c000c00205000a88a7166fdfef96b6]))))
          (.node
            (.node
              (.leaf 4302 (packHex 0 [
                0x1000000000000000690a81,
                0x89d81f389b9e89f0222008f3e3010003a10c32c5c20d0fc8]))
              (.leaf 4303 (packHex 0 [
                0x800000000000008bd6cc55ab,
                0x1aabc844130384d048401f2383810004969041f8fbc62dd8])))
            (.node
              (.leaf 4304 (packHex 0 [
                0x80000000000000,
                0x2c5d00e540328ecde38a00617417a80c3240e0c0eea7569e,
                0xdf7da7a25500310006830a0800991bd7668ac49e84880001,
                0xbc304001d80469a2c603bc444084000351771e1de246f1d2]))
              (.leaf 4305 (packHex 0 [
                0x140000,
                0x91fcdc73bf67dea4ac9f6522c6608e10985512020,
                0xfa098ad4a7a5a91b4a58f8164006f4f181,
                0x80225b991dde99a34bd500028a8808001fba7e09ea02f42d,
                0x682040008a3d4f7ee333d689008500069b0b48537fd986de]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4306 0x10002f46f47684233cbd6)
              (.leaf 4307 (packHex 0 [
                0x400,
                0x2e30018be2542f37869f5e067c023ecc6020,
                0x162325e59adaa89f78000086182000480710e3d7250e2b6])))
            (.node
              (.leaf 4308 (packHex 0 [
                0x400000000000000042d2f900f4356a3a9094603f400fc,
                0x646020063bc90ee23817247881020002233587f79aa8e43c]))
              (.leaf 4309 0x100024512e8e6cc0a65d6)))
          (.node
            (.node
              (.leaf 4310 (packHex 0 [
                0x20,
                0x5b1744fb4b5482a8cc000954201000543a708ba21a018ce]))
              (.leaf 4311 (packHex 0 [
                0x10a792,
                0x99c5d0f568612ac00de001fe428100072d22e9a15918a602])))
            (.node
              (.leaf 4312 (packHex 0 [
                0x10000000000026cda76b97c9022fbd987ce0b23f860,
                0x307e376901c0000000000003a68faf456e6c245d8fdd40c3,
                0x603a30226ef1c300000000000000043c0dd687f9e95b082f,
                0xe28119004b261828274fb406e1b1f038b970055000a40142,
                0x33d9308cb0be8934190000b28810004e25046cbbc7b672,
                0x882080050205c4476001fb89c088000768fe887667604566]))
              (.leaf 4313 0x194dcfb92580b83154))))
        (.node
          (.node
            (.node
              (.leaf 4314 0x22d8bbc343a473284)
              (.leaf 4315 (packHex 0 [
                0x800000000001298f27270af3,
                0x3dc44e6c6e948c1107210c00240100028401f6d3893caf16])))
            (.node
              (.leaf 4316 (packHex 0 [
                0x100000000000000ee79550112,
                0xc1d6dca5d16184c047a01eaf438200023a75d154ad982f7a]))
              (.leaf 4317 (packHex 0 [
                0x200000,
                0x584b795362aab740ae0eeace120230d840c8888020,
                0x1774a8e68b67168d440002d420200573cb3184f7f43cdc4]))))
          (.node
            (.node
              (.leaf 4318 (packHex 0 [
                0x300000000000180f3a374eb49f3065bd7,
                0xece113c18b014c6c080404828128af3ce441eda801440025,
                0xf85020002876474987b76bf0c1030011c67f557a0ff8e19c]))
              (.leaf 4319 (packHex 0 [
                0x4000000000000000a3d197645ed720ed91afe04980143,
                0xd8602001bab13e03ce45e1d6010200039e2c4afb4bfcc370])))
            (.node
              (.leaf 4320 (packHex 0 [
                0x80000000000000051508130ff10feb77acf7a059801c1,
                0xbc606005fbe99c4912a2f57041050003350657610efada12]))
              (.leaf 4321 (packHex 0 [
                0x8000000000007c2cc02b0b940d651a,
                0xc3aea763a8558867cdb900c00000000000000102d8991fff,
                0x15f64b778fc0810020728c08006e038fdb2658c9e4880005,
                0x10304003e072f2568341ad13c08400056fc90c4211ad1936])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4322 (packHex 0 [
                0x3000000000005dc5eb88a93c7734b3fd5,
                0xc5a71fa2ff43ecfcc8043bf26591de687f3891e001f8004f,
                0x645020006ee62a7e07fb44e3c1030002634370949a7968ec]))
              (.leaf 4323 (packHex 0 [
                0x1c00000000000067e6494dd7be277ffa3f2b344,
                0x805730438c2203000000000000003008f26e80b224ecf4cb,
                0x63818e0085e21828ebc8402068b6b453a910071001095142,
                0xf5fc90b475d312aa0001068810001e5dbf3cdc4a21c0,
                0xd8208000f03abf2d3ab8e1c300870004e158000c297f79e0])))
            (.node
              (.leaf 4324 (packHex 0 [
                0x8000000000047be66ccddb0f,
                0x4e3b8928f9788fe18161fa49c4010004de00ceaabe8723ba]))
              (.leaf 4325 (packHex 0 [
                0x600000000000427bcb44175839f39c4d9,
                0x765f198235c25cce48080d169c8745eab0409b2c019c0038,
                0x9450600163231bfe927bdae58106000537ff283664176406]))))
          (.node
            (.node
              (.leaf 4326 (packHex 0 [
                0x20,
                0x252e240d204858b18c000606201000c2fc0a63170da6a3e]))
              (.leaf 4327 0x8bc2bff0ce03ecdc2))
            (.node
              (.leaf 4328 (packHex 0 [
                0x202d35,
                0x4330b5f339fb8fe009c0011f028300038c63f90821c04ac6]))
              (.leaf 4329 (packHex 0 [
                0x10099c,
                0x48df3884462cb72008c000efc2810004b66770c777970a66])))))
        (.node
          (.node
            (.node
              (.leaf 4330 0x100025c7a537ef0efffa6)
              (.leaf 4331 (packHex 0 [
                0x200000,
                0x5ce2a0298889a31922131f092086403711c7020,
                0x15af929ea0bc22acf00000a6182000970c79d1eb34659b0])))
            (.node
              (.leaf 4332 (packHex 0 [
                0xc000000000000024c6de995bab3d7,
                0x4ded6ea134124007ec80e10003a48e9e55311c5d068000c,
                0x9440800465057ed1647c831540870003182e56979d8418a8]))
              (.leaf 4333 0x10016216988ed9e9d121a)))
          (.node
            (.node
              (.leaf 4334 (packHex 0 [
                0xe000000000013d8,
                0xa4b0fa708c6e34a725c6de3644d085735710180000000000,
                0x158176dacc79a1b4d01f4c9c298289012de11c28000000,
                0x138287ee51ff99968a7ab80aa0020a7142001e7c,
                0x6731d96ef67dea0001c4081000aa48b2db5fce5243000001,
                0x84308001df77adc6d79db42bc08700029b60196071a51f1c]))
              (.leaf 4335 (packHex 0 [
                0x480355ca4d3778b490a48027c0074,
                0x6c50200113dd177fb4e57ce681020003b1be4060e9d0abde])))
            (.node
              (.leaf 4336 0x2dcfe89a67808954c)
              (.leaf 4337 0x2b56d2170278d82c4)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4338 (packHex 0 [
                0x600000000000021df33b870faf8c4,
                0xa75c751618c19d00e1a68e08020f63be7ec46c4044d80012,
                0x784020006b9965c834e1cd9400830003761392cab021254e]))
              (.leaf 4339 0x3dea2c75b8a89f4be))
            (.node
              (.leaf 4340 (packHex 0 [
                0x80000000000005,
                0x87f2da271ddd4e3937e351e1b81dc011db30e0c679b4ae68,
                0xf1b93f4fd0803a0008aa0a08001aeac919ecb56ee0780002,
                0x183040004a23047b9b0795338084000eb92af62af15c7c9e]))
              (.leaf 4341 0x1000794a424650d5224e2)))
          (.node
            (.node
              (.leaf 4342 (packHex 0 [
                0x80000000000007ac9b010a9b,
                0x3ebde47b359c881094c067a0038100035b7c3f3f71f0f3be]))
              (.leaf 4343 (packHex 0 [
                0x200000,
                0x11a25a5bb8e40702644de5813f1c8294030e0d08020,
                0x13799ddc73ea3ed6b4000274182000e1f335b0cb9394492])))
            (.node
              (.leaf 4344 (packHex 0 [
                0xc0000000000004e,
                0x53d10a9dc4f91fc2e057be2302a081fc4c90140000000000,
                0x7f1da5b21fbf1e33d063409c802ce88c100794658cc,
                0xeab8a2e9e680248003f78a1001b35a504f0eeb86f1280002,
                0xcc306008ad8c9da5cd0ff80341060004d5ce762793c34ba0]))
              (.leaf 4345 (packHex 0 [
                0xc0000000000007e,
                0x71e6f87ee423ff2b685ffe25c2ea825d0910140000000000,
                0x17077670b27e288a6255fc0ab0033ec8c1057c937fe2,
                0x6f54bf86c880270004748a0c00243de4cbf5bb67b9a00003,
                0xc30600184c566788253dec14106000255c926bc2d8d6394])))))
        (.node
          (.node
            (.node
              (.leaf 4346 (packHex 0 [
                0x40,
                0x4bc805c16ce804a6fc0006da2030008d5d37b86e7103ab8]))
              (.leaf 4347 (packHex 0 [
                0x8000000000019b9d0bbb596e469bae,
                0xd7facaa2d03b603882a100c000000000000000f072af8a99,
                0xa44bb0784c06200148f0c08004b4f92afb1505739580003,
                0xbc3040003c0b7c702f4cb25d8084002a35e63a56111caa0e])))
            (.node
              (.leaf 4348 (packHex 0 [
                0x6000000000006aa2c73dbf2b2f46a899b,
                0x7d9118e223423c46c8080a7875f7d2d6a75611f001940036,
                0x845060007dfd7176c465e073c1060040bee9dca63ab7aaee]))
              (.leaf 4349 0x100032e859d1b646dd212)))
          (.node
            (.node
              (.leaf 4350 (packHex 0 [
                0x6000000000015f2f97,
                0x8fa1e3e26902e10c7f11fe30503f9c5480a0000000000000,
                0x31a645a1d544002e729586e144139808eb50e106cf2edb0f,
                0x826983f199803f800a010a0c00124a3c9aff293c6cf00005,
                0x9c40600595e4355b88678d0f81060002d3273e4b1ebf748e]))
              (.leaf 4351 0x3216cbc488b02e85c))
            (.node
              (.leaf 4352 (packHex 0 [
                0x14000000000000446e7261277f81432,
                0x5ef9bde1b41d68118958e20000000000000000451304de15,
                0xb431574fd6c05800112e8c1800d0548944ead02922d80008,
                0x6840c0089d0b0893397950c2410b000a2a4880838edc6dce]))
              (.leaf 4353 (packHex 0 [
                0xa0000000000019054b3b4f1fd727bf,
                0x7b2ead621827381c5469010000000000000000bb8e3b0f35,
                0x7dfc118a88c06e8019380c0c002590ea24578e479990000b,
                0x3840600674c5cac4fd5059e6c10500034fb32d435986e6a2])))))))

/-- Kernel-checked Algorithm 1 certificate for `4290 ≤ b ≤ 4353`. -/
theorem certChunk_067_ok : ∃ node : CertNode, verifyNode node 4290 4353 = true :=
  ⟨certChunk_067, by decide⟩

private def certChunk_068 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4354 (packHex 0 [
                0x140000,
                0x114e8794c26f20abd91aa6ef9c59875c06f6272020,
                0x2220718c1cdba39f8a427813200569e181,
                0x80426ccd43c5c94f1a0800021a880c00459dca338473d9f2,
                0x682060018479d9c400c2a49080850005e274a593558640b8]))
              (.leaf 4355 (packHex 0 [
                0x1400000000003add9a43017308a1,
                0x67b381450e49875c0b0d6d9224000000000001852b19c356,
                0x87d72024dd068c49058b04576c204000000000000002de9a,
                0x30202b5eb8c767549848042c01b492387000000000000000,
                0x1dab283f7da764ae1afcf01920055be30602b3b6d2969055,
                0x326da00960010d6286018a3834654cc9cd862a0001a7102,
                0x800f2538662c5f6517780000298614002b59778d18a25903,
                0xc820a001f005dac5c4aa8e18808a00070ac5d76411096526])))
            (.node
              (.leaf 4356 0)
              (.leaf 4357 (packHex 0 [
                0xa00000000004fee573,
                0xb64d940c9be19bfead724c3ae45872589100000000000000,
                0x31bbd52e074b0c9ee13fde12010b006d2b0e180a1c5a60b,
                0x93753051b400258004358a1400f4c80c22b8bf4ff2480001,
                0x4c30c004837fa4f83f833f3dc08a0004c62a083af4196c34]))))
          (.node
            (.node
              (.leaf 4358 (packHex 0 [
                0xa000000000005044ad31aff99779d7,
                0x4e914e62cc3ae037b9f901000000000000000312f7a830c9,
                0x57ed365547c099802b540c0c010845414f436b7078200010,
                0xd8406006d2c1b0e7ada7bb0981050015c2b97382494721dc]))
              (.leaf 4359 (packHex 0 [
                0xa000000000000ab441789c73568916,
                0xe3f502221827401c5b18e100000000000000005fdf614b79,
                0x201bff129cc06f00193c8c0c001e1f5abe13278bd570000b,
                0x384060022532291162b4a06641050003c80964b81939b3ac])))
            (.node
              (.leaf 4360 (packHex 0 [
                0x14000000000012edabdc83378aa7b9a,
                0x87bec161b41d70118ed8e2000000000000000040f30b4732,
                0x88084f97b140580011328a18006a616a93f5066a80180008,
                0x6c40c00307a8760a2584cb52c10b0003f3f9e4882bf95468]))
              (.leaf 4361 0x35dd3bcf17e938fca))))
        (.node
          (.node
            (.node
              (.leaf 4362 (packHex 0 [
                0x6000000000018b320c,
                0x60c1fb473837d2310131fe30643fc1c080a0000000000000,
                0xf0b919dfe493ab5201dca614413a008ef80e10430f8f511,
                0xa03310b36a803f800a048a0c003bc673fca92eef4eb80005,
                0x9c406005ca0e82c20581c345410600032f4f4016050602aa]))
              (.leaf 4363 0x2e824faf93b6e3096))
            (.node
              (.leaf 4364 (packHex 0 [
                0x6000000000008fe9d4bf7ac7f021db79a,
                0x3b0118e224423e07c8080ad49af333db4f084e8c01940036,
                0xa05060030f85299b5c9d1de9010600021a2bf84fc808f256]))
              (.leaf 4365 (packHex 0 [
                0x300000000000115395c31a5539cf4455b,
                0xf5f71681dc01c5a44804064055b696caf522d3a40170002e,
                0xb05020013d1263103cf12b1b410300051682243eeec38742]))))
          (.node
            (.node
              (.leaf 4366 (packHex 0 [
                0x80000000000015558dbf8211,
                0x94d1821a196b878087c059092381000236c65a653383609c]))
              (.leaf 4367 (packHex 0 [
                0xc000000000000f0,
                0xbe95663ba56ffb5616e2de2602ec825f9610140000000000,
                0x6beb38242c1f2c5488b37c0ab0034198c100498190b0,
                0x2b2a0999b200270004778a0c005f8a79f9851c0ad5b80003,
                0x10306010559f3db4401f8b3f01060003fd0ab941c0382a72])))
            (.node
              (.leaf 4368 (packHex 0 [
                0xc0000000000009d,
                0xa70859322f6f70fc11c14e2342a281fea390140000000000,
                0x26bdf716fc12ed7434fc4bc09d002d128c100731be406,
                0xb7894f3e5180248003fa8a0c0084cd7af896c7347a200002,
                0xcc306007f4598c228a284a8f410600030d852bb85e9ea528]))
              (.leaf 4369 0x1127994ba6b00b1ff0)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4370 (packHex 0 [
                0x3000000000013cddeab1cb5c0749bb238,
                0x4ba720431204164f48046eb4dd13cb6d06fe42f002000051,
                0x805020069aad067232d4e389810300051f2056c65e5886e6]))
              (.leaf 4371 (packHex 0 [
                0x200000,
                0x1406735f779aff45b7cf7d1ccf23437cc50dc0c9020,
                0xe93fae71bd3ca229c000328202002d8fc0a18b7f7172f0])))
            (.node
              (.leaf 4372 (packHex 0 [
                0x400000,
                0x54e6e6486606b87a2729f130dc0eec08fba07040,
                0x85b64fcf348d43e1400010c184001070e611a2cd188542]))
              (.leaf 4373 0x40002eeb56d1e54aff588)))
          (.node
            (.node
              (.leaf 4374 (packHex 0 [
                0x200000,
                0x9b232234a155b4c0a710f1b0c60cf40719b07020,
                0x34cb225a7395dc4c80000ee1820002d3350a122276a32e]))
              (.leaf 4375 (packHex 0 [
                0x80000000000001d10d9813ef,
                0x33e168c8a69186706d603e11c3810003039ad94dfb4c8a16])))
            (.node
              (.leaf 4376 (packHex 0 [
                0x10000000000000016eb64e,
                0xb04c248f8fde5690354012b6e3010003953d623fc8b0a704]))
              (.leaf 4377 0x438a471c9bba50432))))
        (.node
          (.node
            (.node
              (.leaf 4378 (packHex 0 [
                0xe000000000033961f9c3a3aa681fdd733492a3684d80581,
                0x8190180000000000000d21c743779dce59239c16ec2a028c,
                0x1306e1c2be2ed20ed1d42d49770e00ab0020e0142000fa7,
                0x568495f6fcf2b30001c608100059555f8811163557e00001,
                0x8830800105fe7e0690d28e15c0870004bba8c5d0359b7130]))
              (.leaf 4379 (packHex 0 [
                0x800000000000069edec55053,
                0xa242517acad185c05ce02f3e638100054471e28eb52e34e4])))
            (.node
              (.leaf 4380 (packHex 0 [
                0xc00000000000003966b4ae7bdb5b0,
                0xa6e93d96138126007ff38e10007fbcbb79a02fece710000c,
                0xa4408000c19eda13b2829716008700020463891b53aa8b78]))
              (.leaf 4381 0x200020d0e88be7f92dad6)))
          (.node
            (.node
              (.leaf 4382 (packHex 0 [
                0x20,
                0x8e1dc27d9a9e44f700004bc2010006ab77f1f0101d2fd2]))
              (.leaf 4383 (packHex 0 [
                0x11e4e5,
                0x793089d7ffdac320112002d6028100e2922a6561768f675a])))
            (.node
              (.leaf 4384 (packHex 0 [
                0x2137b7,
                0xd26683ac925d1e800f800265c283000221110d43d5ee2bba]))
              (.leaf 4385 (packHex 0 [
                0x100000000000044ef7280e796,
                0x1d8bab5de70d8af0e440d39484020003a063d61fd035b07a])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4386 (packHex 0 [
                0x200000,
                0x1c1d79b54131ffd5566e06325186214c2232188020,
                0x4e0909b34ee2f0dec00020e1820009ba2a4e756df9e57e]))
              (.leaf 4387 (packHex 0 [
                0x80000000000002,
                0x12284332d9e2ad4848ef8461b81df0120a68e0c274e37e8b,
                0xa24b5e198e003a8008ba8a08006aa5f3d95870fe81c80002,
                0x1c3040000138e40a8291b9c3c084000e0745b5e4119b51be])))
            (.node
              (.leaf 4388 (packHex 0 [
                0x200000000000000025441f,
                0x36687a49922fcd301e40074b830200057ed0c80c884d0802]))
              (.leaf 4389 (packHex 0 [
                0x10000000000211810514d244308d39df3d31625909a,
                0x51157df921c000000000001098425cc21f2fde59c5f360c4,
                0x885800449422030000000000000020b42f6813970da91d96,
                0xa819100879618286053afd84f5a067796a00720010c1142,
                0x364165282b0ac8e06a0001088810004b6dceaca32cd5a0,
                0x20208001fe2544200520cafb4088006bef93bcba80434048]))))
          (.node
            (.node
              (.leaf 4390 0x5750fdd52bc7f7fe4)
              (.leaf 4391 0x3435dd318db0b05ee))
            (.node
              (.leaf 4392 (packHex 0 [
                0xc000000000000005c70f3b3802,
                0x2cccb093d640b48038ff0c08006ff81076452efd4ab00007,
                0x604040015e5a0c1caad140a580830003056e2dd2c5659f2e]))
              (.leaf 4393 0xa4bab0bc932063626))))
        (.node
          (.node
            (.node
              (.leaf 4394 0x10007cfeb9af2da6afca2)
              (.leaf 4395 (packHex 0 [
                0x4000000000000000c5720a9a65a1a003215260510017d,
                0x60200006776b24089d948441020013d1135b4c8c1ce844])))
            (.node
              (.leaf 4396 0x1001184074cca2ead64b6)
              (.leaf 4397 0x3000a1294417a32020988)))
          (.node
            (.node
              (.leaf 4398 (packHex 0 [
                0x1a7b56,
                0x4d398f8c29774da0178004d0030100028e50768c075069f0]))
              (.leaf 4399 0x232fa5379203b16b2))
            (.node
              (.leaf 4400 (packHex 0 [
                0x10000000000030479b7db3cb40be3eacd89efe40461,
                0x90813a0101c000000000000402602e8daf66a6e1789f53c3,
                0x683ae02322e1c3000000000000000588faafdd4f6fd48272,
                0x40811c004c6d18282cf4adee4854ebecc2f0056000a63142,
                0x1b96014e1d22d139d70000b488100057b7e8aadd3980d4,
                0x98208001c7d8b672c79384dd8088000472e144a56d7bf006]))
              (.leaf 4401 0x46c6a0c662865fe5a2)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4402 (packHex 0 [
                0x434418b477b564beb475c02840076,
                0xd0502000090ac352ee8592b84102000221163cb832a5b33a]))
              (.leaf 4403 (packHex 0 [
                0x60000000000000136cc9a04e447c9,
                0x2c568ed612c11b0078138e0800350c731689861ef1a8000c,
                0x1c404000569c236608ae3bddc0830002a9ab16469fec1fb0])))
            (.node
              (.leaf 4404 (packHex 0 [
                0x4000000000000000286b08ca8bbe5d87b997204000101,
                0x10602000719cd78a7e965c53c1020002fb484348c7ead56c]))
              (.leaf 4405 0x200091b24e8479590dd74)))
          (.node
            (.node
              (.leaf 4406 0x5cd089ac5ed60ec42)
              (.leaf 4407 (packHex 0 [
                0x5a86e17ef7507d062dc4c02d0008f,
                0x460200076e7a3f82184c63781020002c2556d99cdf35c6c])))
            (.node
              (.leaf 4408 (packHex 0 [
                0x30000000000f93e783871c8dbb097fdae,
                0xba1130c57a4ab91f8904e2c36fd92cfd7c5c78f402f4009a,
                0xf860200008b7bcf64981ef940103092e4734f530f0eb8942]))
              (.leaf 4409 (packHex 0 [
                0xc00000000000001127d57be310189,
                0x8537e25e120107006a540e10007d75cec94d81949c58000b,
                0x2c40800239769d622783531440870018fec57270e734cec4])))))
        (.node
          (.node
            (.node
              (.leaf 4410 (packHex 0 [
                0x30000000000003dd313a3392d83eab11f,
                0x1cfb11814d80fab9080402b9147672a0ef1442ec0120001f,
                0x6c502000bbf6f3c908aa130e410300033174eef66df41b6e]))
              (.leaf 4411 (packHex 0 [
                0x10000000000000022b4b1a,
                0x430bbc80f0930b703a0015952301000bb7ef321f4e7e5712])))
            (.node
              (.leaf 4412 0x10005c9e95ad495fb85b2)
              (.leaf 4413 (packHex 0 [
                0x3aef27,
                0xb87702d6c0a5d52016200458428400069c237bbc86197b52]))))
          (.node
            (.node
              (.leaf 4414 0xa20e8b9958ac5f69a)
              (.leaf 4415 (packHex 0 [
                0x200000,
                0x90b8ea9350f848d2d884fad0ce0d8c07a5f87020,
                0x405464324aeea80400000f8182000249eefa9b1704ebf6])))
            (.node
              (.leaf 4416 (packHex 0 [
                0x50000000000070aed9,
                0x14c1d618f6254d0892721c347848fd648080000000000000,
                0x22a221beaaff0da14d60a0e1100f3805d938e0c04b055234,
                0xb17518125e80230003bf8a0800aaa37560190ac76a800001,
                0x3030400202ec37e8abc9ca3f0085000a677cd1906b48bf4a]))
              (.leaf 4417 0x3382a29a29cb33eba))))))

/-- Kernel-checked Algorithm 1 certificate for `4354 ≤ b ≤ 4417`. -/
theorem certChunk_068_ok : ∃ node : CertNode, verifyNode node 4354 4417 = true :=
  ⟨certChunk_068, by decide⟩

private def certChunk_069 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4418 (packHex 0 [
                0x800000000000011844fe754c,
                0x60c73c5de44c859059a02c9963810006861a683267328c5c]))
              (.leaf 4419 (packHex 0 [
                0x20,
                0x12fbdfd776d1af34f4000584201000394dfdad4fb04a51e])))
            (.node
              (.leaf 4420 (packHex 0 [
                0x400000,
                0x44a076a5ed6b31448dbbb01311e15841084108040,
                0x82ac050beb73de82800016c1840005ad7a802f982fbdc4]))
              (.leaf 4421 (packHex 0 [
                0x1000000000012286f8a37e1fa,
                0x39f2b9890d5b92d1e6c2eb3724820027baeca66118c783c4]))))
          (.node
            (.node
              (.leaf 4422 (packHex 0 [
                0x20000000000008481e3f495,
                0xdad8ca556caabac5106650582c9203800000000000005d17,
                0x76f8a1eca9ff2bc2de849043001b6ba3868551f298ad88c4,
                0x80ab7a015e00443828500b1fa7e63b549b9f02200054d102,
                0x108455b5581abde1f00006986140021ea580cec491fe3,
                0x40208001060919f1b16869ff808800026bf0886e2f484d76]))
              (.leaf 4423 0x22867301f1b31edce))
            (.node
              (.leaf 4424 (packHex 0 [
                0x140000,
                0x60bcb3c444dae291fe54adfc463888708e6a82020,
                0xe62a7f79cc6087e34c8368159006961181,
                0x8050bd43a90092dedc3700026f8808000a0bba9cc94d194b,
                0x18206000fe304138ce1ca76b4085000261870e25c6e069ee]))
              (.leaf 4425 (packHex 0 [
                0x10000000000000001bb444,
                0x32c32348213bcfb01ec00785c30100028c20ce101feaa1ec])))))
        (.node
          (.node
            (.node
              (.leaf 4426 0x447b41dc9d4d49bde)
              (.leaf 4427 (packHex 0 [
                0xa0000000000001,
                0xf17e578d2df76f47e3ad70618419200d7d10e11ad22ebbc0,
                0xac7761d9ca804d800deb8a0c009f390fcad48de853080007,
                0x2c4060004deaafbc9392ef2001050005b58b6586a9db7e4c])))
            (.node
              (.leaf 4428 (packHex 0 [
                0x23a32a,
                0xc3840dc79c2da18013c00396228200030623f005f447ab96]))
              (.leaf 4429 (packHex 0 [
                0x10000000000000022c5323,
                0x1cf19240c44e901030200fd7a30100042029d0c02a623402]))))
          (.node
            (.node
              (.leaf 4430 (packHex 0 [
                0x200000,
                0xc48cdececc992975e19ddcd0e60ffc0a14307020,
                0x1370f402c41f12cee000011c1820003085b51d3d6bebd24]))
              (.leaf 4431 (packHex 0 [
                0x200000,
                0x3da642d62f4a50fb73f65b30ca0d3407534c7020,
                0x43877146f316431d740000f21820007a560032746f6af0e])))
            (.node
              (.leaf 4432 (packHex 0 [
                0x80000000000869086e586309,
                0xce1805498bcb8e9154219b4b4401000366f4e46d3460b356]))
              (.leaf 4433 (packHex 0 [
                0x20,
                0x3b852c381f47f1e4140007542010007ece0c55f8191f4cc]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4434 (packHex 0 [
                0x300000000000049ffc49f7ad20fea0244,
                0xde61132179c134bd880403a28bf6a282383c8034013c0024,
                0x18504007fc550db165383d1941030008a840c8fbc7534cd4]))
              (.leaf 4435 0x2a073853e28f92280))
            (.node
              (.leaf 4436 0x10016ea0636b9b3344d66)
              (.leaf 4437 (packHex 0 [
                0x60,
                0x2aa7b5b96cdeb211874000bde2050002075294c14471d3ec]))))
          (.node
            (.node
              (.leaf 4438 (packHex 0 [
                0x80000000000ac2c6bc9a48f9,
                0xba8b37e61839201ca02a314c4810010d486a4ec8020cc0c]))
              (.leaf 4439 (packHex 0 [
                0x300000000000cd1e4513775bd5f8cce0b,
                0x8dd1212331845cf7080428031fed50f77bd1445c02100055,
                0x1050200404f3239903c53e0e410300486d704806ef2f4d66])))
            (.node
              (.leaf 4440 (packHex 0 [
                0xa0000000000002308ad6322901ba10,
                0xbd951a21981af80f2970e1000000000000000051d6c20d86,
                0x2da353c33bc052000f488a0c01807406d29cf028b7b00007,
                0xb44060014c00f4af3b925327c10500022cb90a289e6fbbba]))
              (.leaf 4441 (packHex 0 [
                0x10000000000000020ae17b5aa,
                0x6e7429b5436484e04a8020b9a38200021e03e77b78156f5a])))))
        (.node
          (.node
            (.node
              (.leaf 4442 0x1000c2655256054291b94)
              (.leaf 4443 (packHex 0 [
                0x20,
                0x136c89364318f2268cc000cb62010003d6555cb473dcadf2])))
            (.node
              (.leaf 4444 (packHex 0 [
                0x100000000000003,
                0x5540ebd45c5fdee1d6788c61d02068149730e187f7008ddc,
                0x5cc9f44e4c803e0009a20a140a32ada4f8b95889ede00002,
                0x4030a000c19d095df1403b5e4089000291b4236aacc79228]))
              (.leaf 4445 (packHex 0 [
                0x80000000000001,
                0x4535b34c719c3362081477e1981b180f4b18e0c52b20c91d,
                0x6ac12a214d00360007b50a08003a594f4e6f898a20f00001,
                0xf030400095749a07ddb017f4c084000290f70988bf993efc]))))
          (.node
            (.node
              (.leaf 4446 (packHex 0 [
                0x200000,
                0x7882cee89ef246ed613b1fffb1ea2da839e4f48020,
                0x3f8bdb9f8cd95e40fc0002aa1820002f3dc877f8ae6dcb6]))
              (.leaf 4447 0x2234c710e7725a8fa))
            (.node
              (.leaf 4448 (packHex 0 [
                0x80000000000000002009edc51d2d2f20e77a6031000a4,
                0xcc6060116d3db61b22a30f57c10500071ab0cf94e3307cbc]))
              (.leaf 4449 0x77ef990ad64f3738e))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4450 (packHex 0 [
                0x600000000007105eb9,
                0x554a0c4fbe2f29fedad22a36404d264090a0000000000000,
                0x8a02b4315d1d301b66f2f2615c15980a77f0e1081db2c14a,
                0x6ba0c45cfc8044800b5d0a0c004ef803b1ccdea781380006,
                0x28406007f4faa0fe922354da81060002b3acf05badc8079e]))
              (.leaf 4451 0x441220c761c6199c6))
            (.node
              (.leaf 4452 (packHex 0 [
                0x60000000000000c69e646b4933270,
                0x530c8ace1d820e8152448e0807058f205aed8d1e57180018,
                0x28402000f2fb3e585043e21a4103002f126dd6efb701d7ea]))
              (.leaf 4453 0x2000b29483008226bcf0a)))
          (.node
            (.node
              (.leaf 4454 (packHex 0 [
                0x20,
                0x39ba9c3900bacbe0700007d02010003413beb8bb8a6d956]))
              (.leaf 4455 (packHex 0 [
                0x3000000000004ed27c73656fe39fc2207,
                0x3d571ac25e42a6cf08040b32793f5502275397b801b0003d,
                0x45020005c817aede7eae0d141030003249f9144ba90359e])))
            (.node
              (.leaf 4456 0x10002d3f9eb5be525c2d0)
              (.leaf 4457 0x100026a46a5c168c79d6c))))
        (.node
          (.node
            (.node
              (.leaf 4458 (packHex 0 [
                0x20,
                0x1d925990f3af649a100007a02010003674d14e5a445fcda]))
              (.leaf 4459 0x9053e88f44cee8fe2))
            (.node
              (.leaf 4460 (packHex 0 [
                0x225fd1,
                0x6181a6cfb6d4ff20106002a062830004291821bc54026282]))
              (.leaf 4461 0x10002c358b315ad66366e)))
          (.node
            (.node
              (.leaf 4462 (packHex 0 [
                0x800000000000006a250b7cb1,
                0x436bc6438a0b854052c02705038100026548c690ef904586]))
              (.leaf 4463 0x75bffddfe5ccaa456))
            (.node
              (.leaf 4464 (packHex 0 [
                0x300000000000916d519a37d6cb75c37e6,
                0x77ff21232f445810480476822eb02b72e07db7a8020c0054,
                0xc85020005f16ed1fcc43d4cec10300030dbaecb7d9b6c6ec]))
              (.leaf 4465 (packHex 0 [
                0x8000000000000066a2e57918,
                0xa483e294a638600634034cae38100199193d51d54d9ca10]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4466 (packHex 0 [
                0x44fe50ea814d1644695700228005c,
                0x8502003b6dc90b9ada0895d010200022e46634d0d29cfe6]))
              (.leaf 4467 (packHex 0 [
                0x20000000000000004b2,
                0xebddc620eee491602301fc007e703010005ce0693f2f800c,
                0x24e0200347b56196784dd38d4102000335799074f4843f4e])))
            (.node
              (.leaf 4468 0x100171755aa19dc19b634)
              (.leaf 4469 0x400081d6f0a075563ff5e)))
          (.node
            (.node
              (.leaf 4470 (packHex 0 [
                0x8000000000024f69347f9ff5003ee7,
                0xa96bf3a3d45b4073a14900c0000000000000013fdde9b09a,
                0x8495382aacc0870023220c080037e9941e9fae70a7b00005,
                0x5430400856b693dce864da2d4084001ccd84da3d0e75cca6]))
              (.leaf 4471 (packHex 0 [
                0x80000000000060,
                0xe04e6a0745f5a8130ac6dbe3644d2057615900fe379d3245,
                0xcbd7f6f8240077001c798c08002ed5751e0211b8b6e80004,
                0xa03040013b6c6c80c857ba7b40840002e588dea39da70f7a])))
            (.node
              (.leaf 4472 (packHex 0 [
                0xa00000000000260f7b72b6b54692e6,
                0x1cf31d62b838c83476e9010000000000000003133cbdbf1d,
                0xf58c10368940950029408c0c001cad47233ee65de1f80010,
                0x34406000eede7df0fa7602238105000338149b872138f5d2]))
              (.leaf 4473 (packHex 0 [
                0x1022d0,
                0xf61325b21ff6c8e0098001144281000328eb9e6deb738c50])))))
        (.node
          (.node
            (.node
              (.leaf 4474 0x31f121aa4485cdaec)
              (.leaf 4475 (packHex 0 [
                0x109271,
                0x58bd567167dfb4a00fc0027b22810002a08edb47773b4bca])))
            (.node
              (.leaf 4476 (packHex 0 [
                0x40000000000000009c22a3a7fa6d2295a2e4a04700131,
                0xb4602000cc0ee6e907f40bef01020002aba3c4e3392b07ee]))
              (.leaf 4477 (packHex 0 [
                0x20,
                0x69f3bb5b186db0a1c0003e420100051a883bbd96c5d49a]))))
          (.node
            (.node
              (.leaf 4478 (packHex 0 [
                0x1000000000000000fb906f,
                0xf7333f73ff4a2c103260111ce301000417e3000ee7fa07b4]))
              (.leaf 4479 (packHex 0 [
                0x101452,
                0x313e6e0323058320090000fc228100023e918f571cde892a])))
            (.node
              (.leaf 4480 (packHex 0 [
                0x40,
                0x4be32d637420c8a12c0003d620300026e0ad96b730f323c]))
              (.leaf 4481 0x1001d9ebf3c49bd4d3492))))))

/-- Kernel-checked Algorithm 1 certificate for `4418 ≤ b ≤ 4481`. -/
theorem certChunk_069_ok : ∃ node : CertNode, verifyNode node 4418 4481 = true :=
  ⟨certChunk_069, by decide⟩

end Papers.arxiv_2406_06191
