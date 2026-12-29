.PHONY: references check build audit report verify bundle
check: audit
	python3 tools/render.py
	python3 tools/test.py
build:
	lake build Microstates
audit:
	python3 tools/audit.py
report:
	python3 tools/render.py
verify:
	python3 tools/test.py
bundle: check
	python3 tools/bundle.py
references:
	python3 tools/references.py

.PHONY: install-hooks
install-hooks:
	git config --local core.hooksPath .githooks
