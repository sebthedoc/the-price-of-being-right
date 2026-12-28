# One-command local reproduction entry points for "The Price of Being Right".
# Requires: python3 3.12 or later (with the packages pinned in
# verification/requirements.txt for the interval checks) and elan/lake for Lean 4 builds (proofs/lean/lean-toolchain).
# Always invokes Python with -B to avoid writing __pycache__ directories.

PYTHON ?= python3 -B
LEAN_DIR ?= proofs/lean

.PHONY: help text verify-fast verify-lean-scan verify-lean verify-open-problems verify-certs verify-mr-radii verify-g1 verify-fb4 verify-b14 verify-g5-inputs verify-docs verify-all check-release filters

help:
	@echo "Available targets:"
	@echo "  make verify-fast       Fast checks: claims registry, G3 exact-rational, G5 band, DR6 (< 5 s)"
	@echo "  make verify-lean-scan  Comment-aware scan for sorry/admit/axiom/native_decide (< 1 s)"
	@echo "  make verify-lean       lean-scan + lake exe cache get + lake build (5 to 15 min cold)"
	@echo "  make verify-open-problems  Lean on the solved open problems only, with their axioms"
	@echo "  make verify-certs      Tractable interval certificates (~12 to 16 min; excludes 800-tile Cert 5.25)"
	@echo "  make verify-mr-radii   Macroscopic uniqueness radii, 3 worker processes (~6 min)"
	@echo "  make verify-docs       Check links, local paths and the figures of the front page (a few seconds)"
	@echo "  make check-release     All quick checks of an edition against the one before (~30 s; E=vX.Y names the new edition)"
	@echo "  make filters           Compile the C filters that some programs load (winfilt.c needs macOS)"
	@echo "  make text T=FILE.tex   Build one text of the monograph (needs LaTeX with latexmk)"
	@echo "  make verify-all        Run verify-fast, verify-docs, and verify-lean"
	@echo "  make verify-g1         Gap certificate (G1) violation, interval arithmetic (~5 min)"
	@echo "  make verify-fb4        Two-state equilibrium certificates, needs a C++17 compiler (~2 min)"
	@echo "  make verify-b14        Continuum proof of the Law IV theorem (~8 min)"
	@echo "  make verify-g5-inputs  Regenerate the inputs of the G5 band check (~1 min)"
	@echo "  make verify-cert525-full JOBS=6   All 800 tiles of Certificate 8.25 (~39 CPU-h)"
	@echo "  make verify-cert825-second JOBS=6   The same certificate by the second program (~1 CPU-h)"

# One text of the monograph, for example: make text T=monograph/learning/background/do-markets-learn/main.tex
# The files that the texts share are found as common/... from any depth.
text:
	cd $(dir $(T)) && TEXINPUTS=".:$(CURDIR)/monograph:" BIBINPUTS=".:$(CURDIR)/monograph:" latexmk -pdf -interaction=nonstopmode $(notdir $(T))

verify-fast:
	$(PYTHON) verification/validate_claims_registry.py
	$(PYTHON) verification/validate_claims_v410.py
	$(PYTHON) $(LEAN_DIR)/check_g3_800_lean.py
	$(PYTHON) verification/verify_g5_loc_band_repaired.py --no-write
	$(PYTHON) verification/generators/ch3_dr6/verify_dr6_iv.py

verify-lean-scan:
	$(PYTHON) verification/scan_lean.py
	$(PYTHON) verification/check_open_problems.py

verify-lean: verify-lean-scan
	cd $(LEAN_DIR) && lake exe cache get && lake build
	$(PYTHON) verification/check_open_problems.py --lean

verify-open-problems: verify-lean-scan
	cd $(LEAN_DIR) && lake exe cache get
	$(PYTHON) verification/check_open_problems.py --lean

verify-certs:
	@echo "Running tractable interval certificates (~12 to 16 min total)."
	@echo "Note: Certificate 5.25 full 800-tile regeneration is NOT included here."
	$(PYTHON) verification/verify_g5_loc_band_repaired.py --no-write
	$(PYTHON) verification/generators/ch3_dr6/verify_dr6_iv.py
	$(PYTHON) verification/generators/ch3_ratio_bound/verify_ratio_bound.py
	$(PYTHON) verification/generators/ch3_poisson_separation/verify_poisson_separation.py
	$(PYTHON) verification/generators/ob_bond/cert_ob_0073977.py
	$(PYTHON) verification/generators/v370_hidden_poisson/cert_hidden_poisson.py
	$(MAKE) verify-mr-radii

verify-mr-radii:
	mkdir -p build
	VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 \
	$(PYTHON) verification/generators/v410_macro_radii/mr_radii_outward.py --out build/mr_radii_outward.json

verify-docs:
	$(PYTHON) verification/check_docs.py
	$(PYTHON) verification/tex_mathml.py
	$(PYTHON) verification/readme_figures.py --check
	$(PYTHON) verification/evidence.py verify --root monograph

# What is staged or committed is compared with the newest edition. See releases/HOW_TO_RELEASE.md.
check-release:
	$(PYTHON) verification/check_release.py $(if $(E),--edition $(E))

# The shared libraries are not shipped. Each is built next to the program that loads it.
GEN = verification/generators
filters:
	cd $(GEN)/v400_fc_bifurcation && $(CC) -O3 -shared -fPIC -o latfilt.dylib latfilt.c
	cd $(GEN)/v410_threshold_sign && $(CC) -O3 -shared -fPIC -o cu_filter.dylib cu_filter.c
	cd $(GEN)/v400_law4_eq_floor && $(CC) -O3 -march=native -shared -fPIC -o memfilt.dylib memfilt.c
	if [ "$$(uname)" = Darwin ]; then \
	  for d in v400_fc_bifurcation v410_threshold_sign; do \
	    (cd $(GEN)/$$d && $(CC) -O3 -shared -fPIC -o winfilt.dylib winfilt.c -framework Accelerate) || exit 1; \
	  done; \
	else echo "winfilt.c needs Apple's Accelerate framework: not built"; fi

# compiles the Lean files of proofs/disagreements (or FILES="..."); LEAN_DIR as for the other Lean targets
verify-disagreements:
	cd $(LEAN_DIR) && lake exe cache get
	LEAN_DIR=$(abspath $(LEAN_DIR)) $(PYTHON) verification/check_disagreements.py $(FILES)

verify-all: verify-fast verify-docs verify-lean

G1C = verification/generators/v410_g1_certificate
verify-g1:
	$(PYTHON) $(G1C)/certify_g1.py
	$(PYTHON) $(G1C)/check_g1.py

FB4 = verification/generators/v410_fb_certificate
verify-fb4:
	mkdir -p build
	$(CXX) -std=c++17 -O2 -ffp-contract=off -fno-fast-math -o build/fb4_cert_b $(FB4)/cert_b.cpp
	OMP_NUM_THREADS=1 $(PYTHON) $(FB4)/cert_a.py 1 5 0.475783 -4.65556 0.693119
	OMP_NUM_THREADS=1 $(PYTHON) $(FB4)/cert_a.py 1 25 0.571980351 -5.1244832 0.797384209
	build/fb4_cert_b 1 5 0.4758 -4.656 0.6931
	build/fb4_cert_b 1 25 0.572 -5.12 0.797

verify-b14:
	$(PYTHON) verification/generators/sec4_4_continuum/verify_b14_continuum.py

verify-g5-inputs:
	$(PYTHON) verification/upstream/regen_w122_inputs.py

# Full regeneration of Certificate 5.25 (800 tiles, about 40 processor hours).
# One process and one output file per tile, so an interrupted run resumes where
# it stopped.  Usage: make verify-cert525-full JOBS=6
JOBS ?= 6
CERT525_DIR ?= build/cert525

.PHONY: verify-cert525-full
verify-cert525-full:
	mkdir -p $(CERT525_DIR)
	-seq 0 799 | xargs -P $(JOBS) -n 1 sh verification/generators/cert5_25/run_tile.sh "$(CERT525_DIR)" "$(PYTHON)"
	$(PYTHON) verification/generators/cert5_25/check_g3_full.py $(CERT525_DIR) --out $(CERT525_DIR)/summary.json

# The second program for the same certificate, in a copy, so that the stored results stay as they are. It can be stopped and started again.
.PHONY: verify-cert825-second
verify-cert825-second:
	mkdir -p build/cert825_second
	cp verification/generators/cert8_25_second/*.py verification/generators/cert8_25_second/run_all.sh build/cert825_second/
	cd build/cert825_second && sh run_all.sh "$(firstword $(PYTHON))" $(or $(JOBS),2)
