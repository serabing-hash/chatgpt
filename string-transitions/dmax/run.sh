#!/bin/sh
set -eu
cd "$(dirname "$0")"
g++ -std=c++17 -O3 -shared -fPIC cubes.cpp -o cubes.so
python cert.py dm.0804.txt .51228065 bern 11 4
