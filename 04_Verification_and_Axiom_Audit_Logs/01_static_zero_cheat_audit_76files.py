#!/usr/bin/env python3
import glob
import os
import re
import sys

proj_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "01_Lean436_72Modules_Source_Suite")
lean_files = sorted(
    glob.glob(os.path.join(proj_dir, "*.lean")) +
    glob.glob(os.path.join(proj_dir, "Umou", "*.lean")),
    key=lambda p: os.path.relpath(p, proj_dir)
)

print(f"Found {len(lean_files)} .lean files in {proj_dir}")
assert len(lean_files) == 77, f"Expected 77 .lean files, got {len(lean_files)}"

umou_modules = [f for f in lean_files if os.path.basename(f).startswith("Umou_")]
assert len(umou_modules) == 73, f"Expected 73 Umou_*.lean modules, got {len(umou_modules)}"
assert os.path.exists(os.path.join(proj_dir, "Umou.lean")), "Missing Umou.lean!"
assert os.path.exists(os.path.join(proj_dir, "Umou", "Umou_BilateralConservationClosedFormInversionAndDoubleBezoutFourCycleFolding.lean")), "Missing Module 72!"

lakefile_raw = open(os.path.join(proj_dir, "lakefile.lean"), "r", encoding="utf-8").read()
assert "⟨`autoImplicit, false⟩" in lakefile_raw, "lakefile.lean missing global autoImplicit = false!"

def strip_comments_and_strings(src: str) -> str:
    out = []
    i, n, block_depth, in_str = 0, len(src), 0, False
    while i < n:
        if in_str:
            if src[i] == '\\' and i + 1 < n:
                i += 2; continue
            if src[i] == '"':
                in_str = False
            i += 1; continue
        if block_depth > 0:
            if src[i:i+2] == '/-':
                block_depth += 1; i += 2; continue
            if src[i:i+2] == '-/':
                block_depth -= 1; i += 2; continue
            i += 1; continue
        if src[i:i+2] == '/-':
            block_depth = 1; i += 2; continue
        if src[i:i+2] == '--':
            while i < n and src[i] != '\n':
                i += 1
            continue
        if src[i] == '"':
            in_str = True; i += 1; continue
        out.append(src[i]); i += 1
    return ''.join(out)

forbidden_patterns = [
    ("sorry", r"\bsorry\b"),
    ("admit", r"\badmit\b"),
    ("axiom", r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*axiom\b"),
    ("constant", r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*constant\b"),
    ("opaque", r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*opaque\b"),
    ("native_decide", r"\bnative_decide\b"),
    ("Lean.ofReduceBool", r"\bLean\.ofReduceBool\b"),
    ("Lean.ofReduceNat", r"\bLean\.ofReduceNat\b"),
    ("maxRecDepth", r"\bmaxRecDepth\b"),
    ("unsafe", r"\bunsafe\b"),
    ("partial", r"\bpartial\b"),
    ("extern", r"@\[extern"),
    ("implemented_by", r"@\[implemented_by"),
]

modules_56_72 = [
    "Umou_Barrier3StageBDeuringHeilbronnRepulsionAndSmallConductorBounds.lean",
    "Umou_Barrier3StageCEffectiveThresholdAndSingleBarrierFinale.lean",
    "Umou_Barrier4StageAChangLargeSpectrumAndBohrResonanceExtraction.lean",
    "Umou_Barrier4StageBBourgainGreenRestrictionAndHighMomentCompression.lean",
    "Umou_Barrier4StageCGreenTaoZieglerInverseAndMajorArcExclusion.lean",
    "Umou_Barrier4StageDMediumFareySignedBilinearDecorrelationAndGrandFinale.lean",
    "Umou_UnimodularShiftedDivisorSchurLaplacianAndChamberCollapse.lean",
    "Umou_CubeRootPreSiftedChamberPinchAndSemiprimeDichotomy.lean",
    "Umou_BilateralReflectedPreSiftingAndShiftConjugateHilbertCriterion.lean",
    "Umou_BilateralParityTangencyAndTypeIIBilinearBreakingCriterion.lean",
    "Umou_FourthRootPositiveDenominatorHadamardChowlaAndAtomicTriad.lean",
    "Umou_ReflectionInvolutionParityPlateauAndHybridMinorArcErasure.lean",
    "Umou_FilteredSiegelPositivityAndBezoutCRTPhaseDecoupling.lean",
    "Umou/Umou_FenchelFredholmBooleanVariationalAndPGL2BiInvolutionSpectrum.lean",
    "Umou/Umou_LocalSiegelZeroLocusDichotomyAndCubicHalfSpacePurityInversion.lean",
    "Umou/Umou_QuarterCircleHardAnnihilationAndHyperbolicRankOneOrthogonalSpectrum.lean",
    "Umou/Umou_BilateralConservationClosedFormInversionAndDoubleBezoutFourCycleFolding.lean",
    "Umou/Umou_FixedEndpointSelbergLiouvilleParityProjectorAndHybridFiberSwitching.lean",
]

modules_65_72 = modules_56_72[-9:]

total_loc = 0
math_loc = 0
total_bytes = 0
violations = []

for fpath in lean_files:
    relname = os.path.relpath(fpath, proj_dir)
    bname = os.path.basename(fpath)
    raw = open(fpath, "r", encoding="utf-8").read()
    lines = len(raw.splitlines())
    total_loc += lines
    if bname.startswith("Umou_"):
        math_loc += lines
    total_bytes += len(raw.encode("utf-8"))
    code = strip_comments_and_strings(raw)
    for label, pat in forbidden_patterns:
        matches = re.findall(pat, code, flags=re.MULTILINE)
        if matches:
            violations.append((relname, label, len(matches)))
    if relname in modules_56_72:
        if re.search(r"\{\s*ι\s*:\s*Type\*\s*\}", code) or re.search(r":\s*Type\*", code):
            violations.append((relname, "abstract Type*", 1))
        if re.search(r"\bTrue\s*→", code):
            violations.append((relname, "vacuous True ->", 1))
    if relname in modules_65_72:
        if "set_option autoImplicit false" not in code:
            violations.append((relname, "missing explicit set_option autoImplicit false", 1))

m72_raw = open(os.path.join(proj_dir, "Umou", "Umou_BilateralConservationClosedFormInversionAndDoubleBezoutFourCycleFolding.lean"), encoding="utf-8").read()
print(f"Module 72 LoC: {len(m72_raw.splitlines())}, Bytes: {len(m72_raw.encode('utf-8'))}")
print(f"All 72 Umou_*.lean Math Modules LoC: {math_loc:,}")
print(f"All 76 .lean files Total LoC: {total_loc:,}, Total UTF-8 Bytes: {total_bytes:,}")

if violations:
    print("STATIC AUDIT VIOLATIONS:", violations)
    sys.exit(1)
else:
    print("[STATIC AUDIT PASS] 77 .lean files (73 formal math modules + Umou.lean + AxiomAudit.lean + Main.lean + lakefile.lean): global autoImplicit=false, 0 sorry, 0 admit, 0 custom axiom/constant/opaque, 0 native_decide, 0 Lean.ofReduceBool, 0 maxRecDepth, 0 Type* / True -> in Modules 56-72!")
