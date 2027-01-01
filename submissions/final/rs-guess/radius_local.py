"""Build the list bounds against the checkout's Mathlib."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile
import time

import radius_aux_kernel
import radius_chord
from radius_profile import RECOVERED, REFIT, profile
import radius_select
from radius_witness import algebra, generate


def build(work, lake, tilt_cells=None, replay=False, aux_powers=False, aux_scores=False, aux_direct=False, aux_scaled=False, power_blocks=False, pair_rows=False, word_cost=False, wide=False, incidence=None, scalar_tables=False, l2_tables=False, jobs=None, greedy=False):
    paths = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=lake,text=True)
    env = dict(os.environ,LEAN_PATH=str(work)+os.pathsep+paths.strip())
    total = 0
    modules = []

    def compile_module(name,code):
        nonlocal total
        if wide and name in ("RadiusThreshold","RadiusBandRange","RadiusLayer","RadiusLayerHistory"):
            m0,m1 = profile(wide).marks
            code = code.replace("67200",str(m0)).replace("5880",str(m1))
        if name == "RadiusCombined":
            code = code.replace("1267*",f"{sum(profile(wide).protocols)+326}*")
        size = len(code.encode())
        modules.append(name)
        total += size
        print(name,"source",size,flush=True)
        path = work/f"{name}.lean"
        path.write_text(code)
        if jobs is not None:
            return
        out = path.with_suffix(".olean")
        start = time.monotonic()
        subprocess.run(["lean","-j1","-DautoImplicit=false","-DrelaxedAutoImplicit=false",
                        path.name,"-o",out.name],cwd=work,env=env,check=True)
        print(name,round(time.monotonic()-start,2),"s, compiled",out.stat().st_size,flush=True)

    bridge = Path(__file__).with_name("RadiusLocal.lean.in").read_text()
    compile_module("RadiusAlgebra",algebra())
    for name in ("RadiusCounts","RadiusMasks","RadiusPaths","RadiusBasis","RadiusBranch",
                 "RadiusDivide","RadiusPolynomial","RadiusMixture","RadiusBudget",
                 "RadiusFresh","RadiusExposure","RadiusScalar","RadiusRun","RadiusTrial",
                 "RadiusStage","RadiusDraw","RadiusLaw","RadiusRetain","RadiusMarked","RadiusSlot",
                 "RadiusRounds","RadiusTrace","RadiusMidpoint",
                 "RadiusHistory","RadiusQuadratic","RadiusMaximum","RadiusChord","RadiusEndpoint",
                 "RadiusCost","RadiusEnvelope","RadiusClipping","RadiusIndicator",
                 "RadiusChoice","RadiusHistoryClip","RadiusGroup","RadiusAuxDebit",
                 "RadiusAuxHistory","RadiusAuxTrial","RadiusAuxSecant",
                 "RadiusAuxBracket","RadiusPairChord","RadiusAuxBlocks","RadiusAuxInteger","RadiusAuxWeights",
                 "RadiusPairReward","RadiusPairPrices",
                 "RadiusAuxDot","RadiusAuxDotProof",
                 "RadiusAuxPower","RadiusPowerBlock","RadiusPairCheck","RadiusAuxTotals","RadiusScaled",
                 "RadiusPairPoint","RadiusPairMargin","RadiusPairColumn","RadiusPairWeighted",
                 "RadiusPairLower","RadiusPairOffers","RadiusPairScore","RadiusPairRow",
                 "RadiusPairIncome",
                 "RadiusAuxFloor","RadiusAuxPoint","RadiusAuxZero","RadiusAuxAffine",
                 "RadiusReciprocal","RadiusBinaryBlocks","RadiusBinomial","RadiusPositions",
                 "RadiusDigits","RadiusAlign","RadiusPackedPair","RadiusResidual","RadiusSign",
                 "RadiusAffine","RadiusArms","RadiusEndpointSign",
                 "RadiusPeak","RadiusCaps","RadiusAtom","RadiusThreshold",
                 "RadiusMoment","RadiusLayer","RadiusRationalTilt","RadiusTiltFloor",
                 "RadiusTiltScore"):
        compile_module(name,Path(__file__).with_name(name+".lean").read_text())
    compile_module("RadiusAuxTables",radius_aux_kernel.generate())
    compile_module("RadiusChordTables",radius_chord.generate(wide=wide))
    compile_module("RadiusLayerHistory",Path(__file__).with_name("RadiusLayerHistory.lean").read_text())
    for name in ("RadiusBand","RadiusBandRange","RadiusBandPrice","RadiusBandCell","RadiusSite","RadiusAuxSign",
                 "RadiusAuxOrigin","RadiusAuxMean","RadiusAuxRanges","RadiusAuxBounds","RadiusAuxGrid","RadiusAuxLines",
                 "RadiusPairGrid","RadiusPairLines","RadiusPairAllocation","RadiusPairWinner","RadiusPairSite",
                 "RadiusPairMatching","RadiusPairCompare","RadiusPairResult",
                 "RadiusAuxPrices","RadiusAuxInputs","RadiusAuxOffsets","RadiusAuxNatural","RadiusAuxRounded",
                 "RadiusBandSelect","RadiusConstraints",
                 "RadiusDeletion","RadiusRepeat","RadiusReward","RadiusPriced",
                 "RadiusPattern","RadiusSchedule","RadiusLedger","RadiusStored",
                 "RadiusAssemble","RadiusPairMass","RadiusBits","RadiusQuote","RadiusLogPrice","RadiusMass",
                 "RadiusPrefix","RadiusExperiment","RadiusBids",
                 "RadiusDebit","RadiusSuffix","RadiusCapPrice","RadiusBidQuote","RadiusDesign","RadiusIncome"):
        compile_module(name,Path(__file__).with_name(name+".lean").read_text())
    for layer in (0,1):
        compile_module(f"RadiusWitness{layer}",generate(layer,shared=True,wide=wide))
    imports = "import RadiusChordTables\nimport RadiusTrace\nimport RadiusWitness0\nimport RadiusWitness1\n"
    compile_module("RadiusLocal",imports+"".join(bridge.replace("@L@",str(i)) for i in (0,1)))
    compile_module("RadiusSelect",radius_select.generate(wide=wide))
    compile_module("RadiusProtocols",radius_select.generate(protocols=True,wide=wide))
    scores = [] if aux_scores else None
    cover = []
    catalog = [] if aux_direct else None
    points = radius_aux_kernel.collect(scores,cover,catalog)
    compile_module("RadiusCover",Path(__file__).with_name("RadiusCover.lean").read_text())
    compile_module("RadiusAuxLayout",radius_aux_kernel.cover_module(cover))
    compile_module("RadiusAuxCover",Path(__file__).with_name("RadiusAuxCover.lean").read_text())
    for name in ("RadiusAuxCash","RadiusPairCash","RadiusPairCatalog","RadiusPairBook","RadiusPairUnround","RadiusPairRoute","RadiusPairLimit","RadiusPairScalar",
                 "RadiusGroupFold","RadiusGroupSite","RadiusGroupLower","RadiusGroupSum","RadiusGroupLeaf",
                 "RadiusPairSlot","RadiusPairProtocol","RadiusPairMask","RadiusPairDesign","RadiusPairOdds",
                 "RadiusPairTicket","RadiusPairCertified","RadiusPairBundle","RadiusPairChain",
                 "RadiusAuxCoeffs","RadiusAuxSum","RadiusAuxCheck","RadiusAuxCell"):
        compile_module(name,Path(__file__).with_name(name+".lean").read_text())
    compile_module("RadiusGroupBridge",radius_select.generate(module="RadiusGroupBridge",wide=wide))
    for name in ("RadiusCollect","RadiusGroupData","RadiusGroupScalar","RadiusGroupQuad",
                 "RadiusGroupRound","RadiusGroupTerms","RadiusGroupPrice","RadiusGroupFee","RadiusGroupTotal"):
        compile_module(name,Path(__file__).with_name(name+".lean").read_text())
    compile_module("RadiusScalarLeaf",radius_select.generate(module="RadiusScalarLeaf",wide=wide))
    compile_module("RadiusRoundedLeaf",radius_select.generate(module="RadiusRoundedLeaf",wide=wide))
    for name in ("RadiusGroupInterval","RadiusGroupResidual","RadiusGroupHistory",
                 "RadiusGroupChord","RadiusGroupCurvature","RadiusGroupBinomial",
                 "RadiusGroupEnvelope","RadiusGroupErrors","RadiusGroupPerturb",
                 "RadiusGroupProjection","RadiusGroupArms","RadiusGroupBucket","RadiusGroupIndex",
                 "RadiusGroupMerge","RadiusGroupCell","RadiusGroupPlan","RadiusGroupCertificate",
                 "RadiusGroupSigns","RadiusGroupJoin"):
        compile_module(name,Path(__file__).with_name(name+".lean").read_text())
    compile_module("RadiusCellLeaf",radius_select.generate(module="RadiusCellLeaf",wide=wide))
    for name in ("RadiusGroupCover","RadiusGroupInputs","RadiusGroupCuts","RadiusGroupLines",
                 "RadiusGroupUniform","RadiusGroupFrame","RadiusGroupDirected","RadiusGroupLocal",
                 "RadiusGroupAnalytic","RadiusGroupDecimal","RadiusGroupPowers","RadiusGroupFields",
                 "RadiusGroupOutward","RadiusGroupTicks","RadiusGroupGap",
                 "RadiusGroupTelescope","RadiusGroupBoundary","RadiusGroupExact",
                 "RadiusGroupExactFields","RadiusGroupRates",
                 "RadiusGroupRange","RadiusGroupCutTicks","RadiusGroupPlain","RadiusGroupSkip",
                 "RadiusGroupSquare","RadiusGroupAmount","RadiusGroupSign","RadiusGroupVector",
                 "RadiusGroupInteger","RadiusGroupEvaluator","RadiusGroupConstruct",
                 "RadiusGroupTickProof","RadiusGroupCheck","RadiusFastTable",
                 "RadiusFastSign","RadiusFastProof","RadiusGroupAll",
                 "RadiusGroupBatch","RadiusGroupShift","RadiusGroupPacked",
                 "RadiusGroupFormula","RadiusGroupCompile","RadiusGroupPacket",
                 "RadiusGroupEncode","RadiusGroupBounds","RadiusGroupTile",
                 "RadiusL2Fresh","RadiusL2Prefix","RadiusL2Select","RadiusL2Excess",
                 "RadiusL2Round","RadiusL2Size","RadiusL2Split","RadiusL2Law",
                 "RadiusL2Mean","RadiusL2Chord","RadiusL2Band","RadiusL2Clip",
                 "RadiusL2Coin","RadiusL2Cov","RadiusL2Moment","RadiusL2Rows",
                 "RadiusL2Variance","RadiusL2Sample","RadiusL2Tail","RadiusL2Trim",
                 "RadiusL2Dual","RadiusL2Mix","RadiusL2Basis","RadiusL2Bonus",
                 "RadiusL2Pair","RadiusL2Star","RadiusL2Loss","RadiusL2Average",
                 "RadiusL2Value","RadiusL2Interpolate","RadiusL2Menu","RadiusL2Stars",
                 "RadiusL2Late","RadiusL2TrimScore","RadiusL2Trimmed","RadiusL2Trial",
                 "RadiusL2List","RadiusL2Probability","RadiusL2Experiment",
                 "RadiusL2Dimension","RadiusL2Frame","RadiusL2Order","RadiusL2Ready",
                 "RadiusL2Edges","RadiusL2Record","RadiusL2Realize","RadiusL2Prior",
                 "RadiusL2PairPrior","RadiusL2Pick","RadiusL2Outside","RadiusL2Inside",
                 "RadiusL2OutsideBits","RadiusL2InsideBits","RadiusL2InterpBound",
                 "RadiusL2InterpRare","RadiusL2StarLaw","RadiusL2StarFrame",
                 "RadiusL2StarPay","RadiusL2StarBits","RadiusL2StarRare",
                 "RadiusL2Plain","RadiusL2Credit","RadiusL2Paid","RadiusL2Path",
                 "RadiusL2Build","RadiusL2PlainTest","RadiusL2PlainScore",
                 "RadiusL2PlainPrice","RadiusL2PlainRare","RadiusL2Odds",
                 "RadiusL2Normalized","RadiusL2Components","RadiusL2Certificate",
                 "RadiusL2Numeric","RadiusL2Constants","RadiusL2Quote","RadiusL2Cloud",
                 "RadiusL2CloudPrior","RadiusL2CloudPrice","RadiusL2Hit",
                 "RadiusL2Block","RadiusL2BlockEndpoints","RadiusL2Boundary",
                 "RadiusL2GroupSum","RadiusL2Fraction","RadiusL2Binomial",
                 "RadiusL2MeanFraction","RadiusL2Gain","RadiusL2BlockRound",
                 "RadiusL2PairBonus","RadiusL2Cell","RadiusL2Piece","RadiusL2Partition",
                 "RadiusL2Site","RadiusL2Offer","RadiusL2Reward","RadiusL2Mask",
                 "RadiusL2MaskPrice","RadiusL2Inter","RadiusL2InterPrice",
                 "RadiusL2Entry","RadiusL2FastBern","RadiusL2FastChord",
                 "RadiusL2FastMask","RadiusL2FastRound","RadiusL2EntrySound","RadiusL2Sheet","RadiusL2Grid",
                 "RadiusL2Adjust","RadiusL2CoverCells","RadiusL2BandSum",
                 "RadiusL2Supply","RadiusL2Regions","RadiusL2Restrict"):
        compile_module(name,Path(__file__).with_name(name+".lean").read_text())
    compile_module("RadiusLeafOrder",radius_select.generate(module="RadiusLeafOrder",wide=wide))
    compile_module("RadiusLeafInteger",radius_select.generate(module="RadiusLeafInteger",wide=wide))
    compile_module("RadiusLeafCheck",radius_select.generate(module="RadiusLeafCheck",wide=wide))
    if greedy:
        import radius_greedy
        import radius_literal
        for name in ("RadiusGreedy", "RadiusLiteral", "RadiusBridgeLiteral",
                     "RadiusBridgeVector", "RadiusLiteralFast"):
            compile_module(name, Path(__file__).with_name(name+".lean").read_text())
        compile_module("RadiusBridge",radius_select.generate(module="RadiusBridge",wide=wide))
        def record(layer,i):
            return (f"open Literal.Church in\ndef d{i} : ChurchData := {radius_literal.data(layer,i,wide)}\n"
                    f"theorem ok{i} : compiled {i} = d{i}.raw := by rfl")
        for name,code in radius_greedy.modules(wide,incidence,module="RadiusBridge",
                checker=lambda layer,i:f"litTest d{i}",
                sound=lambda layer,i:f"lit_sound {i} (d := d{i}) ok{i} (by decide +kernel)",
                prelude=record):
            compile_module(name,code)
    elif incidence:
        from radius_cover import lean_masks
        compile_module("RadiusMasksChecked",lean_masks(incidence,wide))
        if wide and jobs is None:
            from radius_packet_cert import sample
            for layer,index in enumerate((2,7)):
                compile_module(f"RadiusPacketSample{layer}",sample(layer,index))
        if scalar_tables:
            import radius_scalar_cert
            for name,code in radius_scalar_cert.modules(wide,incidence):
                compile_module(name,code)
        else:
            import radius_plain
            compile_module("RadiusPaid",radius_plain.generate(wide))
    if catalog is not None:
        compile_module("RadiusAuxDirect",radius_aux_kernel.direct_sample(catalog,cover))
    if aux_scaled:
        from radius_scaled_kernel import error_modules
        for name,code in error_modules():
            compile_module(name,code)
    if pair_rows:
        from radius_scaled import replay as replay_scaled
        from radius_scaled_kernel import pair_modules, routes_module
        prices = []
        pair_cells = replay_scaled(interpolate=True,catalog=prices,adaptive=bool(wide))
        for name,code in pair_modules(prices,pair_cells):
            compile_module(name,code)
        compile_module("RadiusPairRoutes",routes_module(prices))
        import radius_pair_cert
        for name,code in radius_pair_cert.modules(prices):
            compile_module(name,code)
        compile_module("RadiusPairMain",radius_pair_cert.main_module(wide,masks=bool(incidence),scalar=scalar_tables))
        if scalar_tables:
            compile_module("RadiusPairList",radius_pair_cert.list_module(wide))
    if l2_tables:
        import radius_l2_bands
        for name,code in radius_l2_bands.modules():
            compile_module(name,code)
        compile_module("RadiusL2Final",Path(__file__).with_name("RadiusL2Final.lean").read_text())
        if wide and pair_rows and scalar_tables:
            compile_module("RadiusCombined",Path(__file__).with_name("RadiusCombined.lean").read_text())
    if power_blocks:
        from radius_scaled_kernel import power_modules
        for name,code in power_modules():
            compile_module(name,code)
    if aux_powers:
        for name,code in radius_aux_kernel.power_modules(points):
            compile_module(name,code)
    if scores is not None:
        for name,code in radius_aux_kernel.score_modules(scores):
            compile_module(name,code)
    if word_cost:
        from radius_batch_kernel import word_modules
        for name,code in word_modules():
            compile_module(name,code)
    print("Total Lean source",total,flush=True)
    if jobs is not None:
        from radius_build import compile_closure
        target = "RadiusCombined" if l2_tables else "RadiusPairList"
        modules = compile_closure(work, target, env, jobs)
        print(target, "source bytes", sum((work/f"{n}.lean").stat().st_size for n in modules))
    if replay:
        diagnostic = Path(__file__).with_name("RadiusReplay.lean").resolve()
        subprocess.run(["lean","-j1","--run",str(diagnostic),*modules],
                       cwd=work,env=env,check=True)
    if tilt_cells:
        from radius_tilt_kernel import replay_source
        compile_module("RadiusCellDiagnostic",replay_source(tilt_cells,wide=wide))


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lake",type=Path,help="Lake checkout with built Mathlib dependencies")
    parser.add_argument("--cells","--tilt-cells",dest="tilt_cells",type=Path,nargs="+")
    parser.add_argument("--greedy",action="store_true",help="use contiguous per-leaf grids from radius_greedy.py")
    parser.add_argument("--jobs", type=int,
                        help="build only the list theorem and its imports with this many Lean workers")
    variants = parser.add_mutually_exclusive_group()
    variants.add_argument("--recovered",dest="wide",action="store_const",const=RECOVERED,
                          help="use 69000/6000 marks in the parallel list proof")
    variants.add_argument("--refit",dest="wide",action="store_const",const=REFIT,
                          help="use refitted corrections with the same 69000/6000 marks")
    variants.add_argument("--wide",action="store_true",help="use the 70000/6100-mark proof")
    parser.add_argument("--l2-tables",action="store_true",help="check all L2 frequency bands")
    parser.add_argument("--scalar-tables",action="store_true",help="prove every assigned cell with the natural-number checker")
    parser.add_argument("--incidence",type=Path,nargs=2,help="two interval assignment files from radius_slots.py")
    parser.add_argument("--replay",action="store_true",help="time kernel replay of the compiled research modules")
    parser.add_argument("--aux-powers",action="store_true",help="compare distinct auxiliary powers in Lean")
    parser.add_argument("--aux-scores",action="store_true",help="check both auxiliary endpoint sums in Lean")
    parser.add_argument("--aux-direct",action="store_true",help="derive 133 auxiliary score pairs in Lean")
    parser.add_argument("--aux-scaled",action="store_true",help="compare rounded and scaled chord errors in Lean")
    parser.add_argument("--power-blocks",action="store_true",help="compare powers on the pair chord cover")
    parser.add_argument("--pair-rows",action="store_true",help="derive all pair chord cell signs in Lean")
    parser.add_argument("--word-cost",action="store_true",help="profile correction words on synthetic packed inputs")
    args = parser.parse_args()
    if args.wide is REFIT:
        args.greedy = True
    if args.greedy and (args.wide not in (RECOVERED, REFIT) or not args.scalar_tables):
        parser.error("--greedy requires --recovered or --refit and --scalar-tables")
    if args.scalar_tables and not args.incidence:
        parser.error("--scalar-tables requires --incidence")
    if args.wide in (RECOVERED, REFIT) and args.jobs is None:
        parser.error("--recovered and --refit require --jobs")
    if args.jobs is not None:
        if args.jobs < 1 or not (args.wide and args.pair_rows and args.scalar_tables):
            parser.error("--jobs requires a positive count and (--wide, --recovered or --refit) --pair-rows --scalar-tables")
        if any((args.tilt_cells, args.word_cost, args.aux_powers, args.aux_scores,
                args.aux_direct, args.aux_scaled, args.power_blocks)):
            parser.error("--jobs builds the theorem closure only. Run diagnostics separately.")
    with tempfile.TemporaryDirectory() as work:
        build(Path(work),args.lake,args.tilt_cells,args.replay,args.aux_powers,args.aux_scores,args.aux_direct,args.aux_scaled,args.power_blocks,args.pair_rows,args.word_cost,args.wide,args.incidence,args.scalar_tables,args.l2_tables,args.jobs,args.greedy)
